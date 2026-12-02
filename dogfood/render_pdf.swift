// Render pages of a (scanned) PDF to PNG so that they can be read as images.
// Usage: swift dogfood/render_pdf.swift <file.pdf> <out_dir> <first_page> <last_page>
// macOS only (PDFKit). Old papers on users.renyi.hu / matwbn.icm.edu.pl are image scans without
// a text layer; the Read tool needs poppler for PDFs, which is not installed here.
import PDFKit
import AppKit
let args = CommandLine.arguments
let doc = PDFDocument(url: URL(fileURLWithPath: args[1]))!
let outDir = args[2]
let from = Int(args[3])!, to = Int(args[4])!
print("pages", doc.pageCount)
for i in from...min(to, doc.pageCount) {
  let page = doc.page(at: i-1)!
  let r = page.bounds(for: .mediaBox)
  let scale: CGFloat = 2.0
  let img = NSImage(size: NSSize(width: r.width*scale, height: r.height*scale))
  img.lockFocus()
  NSColor.white.set(); NSRect(x:0,y:0,width:r.width*scale,height:r.height*scale).fill()
  let ctx = NSGraphicsContext.current!.cgContext
  ctx.scaleBy(x: scale, y: scale)
  page.draw(with: .mediaBox, to: ctx)
  img.unlockFocus()
  let rep = NSBitmapImageRep(data: img.tiffRepresentation!)!
  let png = rep.representation(using: .png, properties: [:])!
  try! png.write(to: URL(fileURLWithPath: "\(outDir)/page\(i).png"))
}
