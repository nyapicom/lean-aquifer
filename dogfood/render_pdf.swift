// Render pages of a PDF or extract its text layer for paper reading (ADR 0029, 0032).
// Usage:
//   swift dogfood/render_pdf.swift <file.pdf> <out_dir> <first_page> <last_page> [--text] [--png] [--scale N]
// Notes:
// - `--text`: extract embedded text to `<out_dir>/text.txt` (0 image tokens when a text layer exists).
// - Default image output: JPEG (scale 1.5, quality 0.78) to cut image size ~5-7x vs 2x PNG while
//   keeping formulas sharp. Pass `--scale 2.0 --png` for a specific page if small subscripts blur.
import PDFKit
import AppKit

let args = Array(CommandLine.arguments.dropFirst())
guard args.count >= 4 else {
  fputs("Usage: swift dogfood/render_pdf.swift <pdf> <out_dir> <first> <last> [--text] [--png] [--scale N]\n", stderr)
  exit(2)
}
let pdfPath = args[0]
let outDir = args[1]
let from = max(1, Int(args[2]) ?? 1)
let reqTo = Int(args[3]) ?? 1
var textOnly = false
var usePng = false
var scale: CGFloat = 1.5
var idx = 4
while idx < args.count {
  switch args[idx] {
  case "--text": textOnly = true
  case "--png": usePng = true
  case "--scale":
    if idx + 1 < args.count, let v = Double(args[idx + 1]) { scale = CGFloat(v); idx += 1 }
  default: break
  }
  idx += 1
}

try FileManager.default.createDirectory(atPath: outDir, withIntermediateDirectories: true)
guard let doc = PDFDocument(url: URL(fileURLWithPath: pdfPath)) else {
  fputs("Failed to open PDF: \(pdfPath)\n", stderr)
  exit(1)
}
let to = min(reqTo, doc.pageCount)
var totalTextChars = 0
var pageTexts: [String] = []
for i in from...max(from, to) where i <= doc.pageCount {
  let txt = (doc.page(at: i - 1)?.string ?? "").trimmingCharacters(in: .whitespacesAndNewlines)
  totalTextChars += txt.count
  pageTexts.append("=== Page \(i) (\(txt.count) chars) ===\n\(txt)\n")
}
print("pages \(doc.pageCount) range \(from)..\(to) text_chars \(totalTextChars)")

if textOnly {
  let outPath = "\(outDir)/text.txt"
  try pageTexts.joined(separator: "\n").write(toFile: outPath, atomically: true, encoding: .utf8)
  print("wrote \(outPath)")
  exit(0)
}

for i in from...max(from, to) where i <= doc.pageCount {
  let page = doc.page(at: i - 1)!
  let r = page.bounds(for: .mediaBox)
  let size = NSSize(width: r.width * scale, height: r.height * scale)
  let img = NSImage(size: size)
  img.lockFocus()
  NSColor.white.set()
  NSRect(origin: .zero, size: size).fill()
  let ctx = NSGraphicsContext.current!.cgContext
  ctx.scaleBy(x: scale, y: scale)
  page.draw(with: .mediaBox, to: ctx)
  img.unlockFocus()
  let rep = NSBitmapImageRep(data: img.tiffRepresentation!)!
  let (ext, data): (String, Data) = usePng
    ? ("png", rep.representation(using: .png, properties: [:])!)
    : ("jpg", rep.representation(using: .jpeg, properties: [.compressionFactor: 0.78])!)
  let outPath = "\(outDir)/page\(i).\(ext)"
  try data.write(to: URL(fileURLWithPath: outPath))
}
