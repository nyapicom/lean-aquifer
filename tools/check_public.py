"""Check Git's index for private metadata and likely credentials, without printing values."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from public_logs import HOME, TEMP, UUID, EVENT, VERIFY, PRIVATE_FIELDS, LABELED_ID

RULES = {
    "home path": HOME,
    "temporary path": TEMP,
    "verify path": VERIFY,
    "local UUID": UUID,
    "event ID": EVENT,
    "labeled ID": LABELED_ID,
    "private field": re.compile(r'(?i)["\x27](?:' + "|".join(sorted(PRIVATE_FIELDS)) + r')["\x27]\s*:'),
    "chat link": re.compile(r"https?://(?:claude\.ai/(?:chat|artifact)|chatgpt\.com/c)/[\w-]+"),
    "email": re.compile(r"(?i)[\w.+%-]{1,64}@(?!users\.noreply\.github\.com\b)[\w.-]+\.[a-z]{2,}\b"),
    "phone": re.compile(r"(?<!\d)(?:0|\+81[- ]?)[789]0[- ]?\d{4}[- ]?\d{4}(?!\d)"),
    "private key": re.compile(r"-----BEGIN (?:[A-Z0-9 ]+ )?PRIVATE KEY-----"),
    "provider key": re.compile(r"\b(?:gh[pousr]_|github_pat_|sk-(?:proj-|ant-)?|AKIA|ASIA|AIza|"
                               r"xox[baprs]-|glpat-|npm_|hf_)[a-zA-Z0-9_-]{20,}\b"),
    "auth header": re.compile(r"(?i)\b(?:bearer|basic)\s+[a-z0-9+/_.=-]{20,}"),
    "credential URL": re.compile(r"(?i)https?://[^\s/:@]+:[^\s/@]+@[^\s/]+"),
    "credential": re.compile(r"""(?i)\b(?:password|secret|api[-_]?key|(?:access|auth|refresh)[-_]?token|token)\b["']?\s*[:=]\s*["']?[a-z0-9_./+=-]{12,}"""),
    "token location": re.compile(r"\bsecret/access_token\.[A-Za-z0-9]{6,}"),
}
PRIVATE_PATH = re.compile(r"(?i)(?:^|/)(?:\.env(?:\..*)?|id_(?:rsa|ed25519)|credentials\.json|"
                          r"mcp\.local\.json|calls\.ndjson|[^/]*\.(?:pem|key|p12|sqlite(?:-.*)?))$")


def git(*args):
    return subprocess.check_output(["git", *args])


def staged_files(all_files):
    changed = None if all_files else set(git("diff", "--cached", "--no-renames", "--name-only",
                                               "--diff-filter=ACMT", "-z").split(b"\0"))
    for row in git("ls-files", "--stage", "-z").split(b"\0"):
        if not row:
            continue
        info, path = row.split(b"\t", 1)
        mode, oid, stage = info.split()
        if stage != b"0":
            sys.exit("Resolve conflicts before checking the index.")
        if mode != b"160000" and (changed is None or path in changed):
            yield os.fsdecode(path), oid


def findings(text):
    for label, pattern in RULES.items():
        match = pattern.search(text)
        if match:
            yield label, text.count("\n", 0, match.start()) + 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="scan all tracked files in the index")
    args = parser.parse_args()
    os.chdir(os.fsdecode(git("rev-parse", "--show-toplevel").rstrip(b"\n")))
    # An optional, local identity pin protects both author and committer metadata.
    expected = subprocess.run(["git", "config", "--local", "--get", "aquifer.publicIdentity"],
                              capture_output=True, check=False)
    if expected.returncode not in (0, 1):
        sys.exit("Cannot read the local public identity setting.")
    if expected.returncode == 0:
        for key in ("GIT_AUTHOR_IDENT", "GIT_COMMITTER_IDENT"):
            if git("var", key).rsplit(b" ", 2)[0] != expected.stdout.rstrip(b"\n"):
                sys.exit(f"{key} differs from aquifer.publicIdentity. Check Git identity.")
    failed = False
    with subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as proc:
        for path, oid in staged_files(args.all):
            proc.stdin.write(oid + b"\n")
            proc.stdin.flush()
            actual, kind, size = proc.stdout.readline().split()
            if actual != oid or kind != b"blob":
                sys.exit("Cannot read staged file.")
            data = proc.stdout.read(int(size))
            if proc.stdout.read(1) != b"\n":
                sys.exit("Cannot read complete staged file.")
            if PRIVATE_PATH.search(path) or any(findings(path)):
                print("Blocked private filename (path withheld).", file=sys.stderr)
                failed = True
                continue
            # Scan raw text and JSON string escapes, including embedded CLI event excerpts.
            text = data.decode("utf-8", errors="replace").replace(r'\"', '"').replace(r"\/", "/")
            for label, line in findings(text):
                print(f"{path}:{line}: possible {label} (value withheld)", file=sys.stderr)
                failed = True
        proc.stdin.close()
        if proc.wait():
            sys.exit("Git could not read the index.")
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
