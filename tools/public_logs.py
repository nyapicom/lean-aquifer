"""Clean records at the public log boundary. Never edit a staged file automatically."""
import re

# Match path components, including macOS temporary directories and Windows homes.
HOME = re.compile(r"(?i)(?:/(?:Users|home)/|[a-z]:[\\/]+Users[\\/]+)[^/\\\s\"'<>:()]+")
TEMP = re.compile(r"/(?:private/)?var/folders/[^/\s]+/[^/\s]+(?:/[T0C])?")
VERIFY = re.compile(r"(?:\$TMPDIR|/(?:private/)?tmp)/aquifer-verify-[\w-]+/AquiferVerify[0-9a-f]{32}\.lean")
UUID = re.compile(r"(?i)(?:att:)?\b[0-9a-f]{8}(?:-[0-9a-f]{4}){3}-[0-9a-f]{12}\b|att:[a-f0-9]{8}-…")
EVENT = re.compile(r"\b(?:toolu|req|msg)_[a-zA-Z0-9_-]{12,}")
PRIVATE_FIELDS = {
    "session_id", "uuid", "request_id", "tool_use_id", "parent_tool_use_id",
    "credential_expires_at", "account_id", "user_id", "organization_id",
    "api_key", "access_token", "refresh_token", "authorization", "password",
}
LABELED_ID = re.compile(r"""(?i)\b(?:session_id|request_id|tool_use_id|account_id|credential_expires_at)\b[\\'"]*\s*[:=]\s*[\\'"]*[\w.:+-]+""")


def clean_text(text):
    text = LABELED_ID.sub("[private field]", text)
    text = HOME.sub("~", text)
    text = TEMP.sub("$TMPDIR", text)
    text = VERIFY.sub("AquiferVerify.lean", text)
    text = UUID.sub("[local id]", text)
    return EVENT.sub("[event id]", text)


def clean(value):
    if isinstance(value, dict):
        return {k: clean(v) for k, v in value.items() if k.lower() not in PRIVATE_FIELDS}
    if isinstance(value, list):
        return [clean(v) for v in value]
    return clean_text(value) if isinstance(value, str) else value


def public_run(record):
    """Keep measurement data and proof text, drop provider metadata and raw event tails."""
    record = clean(record)
    if isinstance(record, dict) and "task" in record and "result" in record:
        for call in record.get("calls", []):
            call.pop("id", None)  # only needed to join tool replies during the run
        result = record.get("result")
        if isinstance(result, dict):
            result.pop("raw", None)
    return record
