"""Convert the paper's vector SVG figures into self-contained vector PDF 1.4 files for pdflatex."""

from __future__ import annotations

import re
import xml.etree.ElementTree as ET
import zlib
from pathlib import Path

# Standard Adobe AFM character widths (per 1000 units) for Times-Roman / Bold / Italic
TIMES_WIDTHS: dict[str, int] = {
    " ": 250, "!": 333, '"': 408, "#": 500, "$": 500, "%": 833, "&": 778, "'": 333,
    "(": 333, ")": 333, "*": 500, "+": 564, ",": 250, "-": 333, ".": 250, "/": 278,
    "0": 500, "1": 500, "2": 500, "3": 500, "4": 500, "5": 500, "6": 500, "7": 500,
    "8": 500, "9": 500, ":": 278, ";": 278, "<": 564, "=": 564, ">": 564, "?": 444,
    "[": 333, "]": 333, "_": 500, "\u2013": 500,
    "A": 722, "B": 667, "C": 667, "D": 722, "E": 611, "F": 556, "G": 722, "H": 722,
    "I": 333, "J": 389, "K": 722, "L": 611, "M": 889, "N": 722, "O": 722, "P": 556,
    "Q": 722, "R": 667, "S": 556, "T": 611, "U": 722, "V": 722, "W": 944, "X": 722,
    "Y": 722, "Z": 611,
    "a": 444, "b": 500, "c": 444, "d": 500, "e": 444, "f": 333, "g": 500, "h": 500,
    "i": 278, "j": 278, "k": 500, "l": 278, "m": 778, "n": 500, "o": 500, "p": 500,
    "q": 500, "r": 333, "s": 389, "t": 278, "u": 500, "v": 500, "w": 722, "x": 500,
    "y": 500, "z": 444,
}


def text_width_pt(text: str, size: float, bold: bool = False) -> float:
    scale = 1.03 if bold else 1.0
    total = sum(TIMES_WIDTHS.get(ch, 500) for ch in text)
    return total * scale * size / 1000.0


def parse_color(val: str | None) -> tuple[float, float, float] | None:
    if not val or val == "none":
        return None
    s = val.strip().lstrip("#")
    if len(s) == 3:
        s = "".join(ch * 2 for ch in s)
    r = int(s[0:2], 16) / 255.0
    g = int(s[2:4], 16) / 255.0
    b = int(s[4:6], 16) / 255.0
    return (r, g, b)


def pdf_escape_winansi(text: str) -> str:
    raw = text.encode("cp1252")
    out: list[str] = []
    for b in raw:
        if b in (40, 41, 92):  # (, ), \
            out.append("\\" + chr(b))
        elif 32 <= b <= 126:
            out.append(chr(b))
        else:
            out.append(f"\\{b:03o}")
    return "".join(out)


def convert_svg_to_pdf(svg_path: Path, pdf_path: Path) -> None:
    tree = ET.parse(svg_path)
    root = tree.getroot()
    vb = [float(v) for v in root.attrib["viewBox"].split()]
    _, _, W, H = vb

    cmds: list[str] = ["1 J 1 j"]
    ext_gstates: dict[str, float] = {"GS100": 1.0}

    def get_gs(alpha: float) -> str:
        key = f"GS{int(round(alpha * 100)):03d}"
        ext_gstates[key] = alpha
        return key

    def set_paint(elem: ET.Element) -> tuple[bool, bool]:
        fill_col = parse_color(elem.attrib.get("fill", "#000000"))
        stroke_col = parse_color(elem.attrib.get("stroke", "none"))
        fill_op = float(elem.attrib.get("fill-opacity", "1.0"))
        gs = get_gs(fill_op)
        cmds.append(f"/{gs} gs")
        if fill_col is not None:
            cmds.append(f"{fill_col[0]:.4f} {fill_col[1]:.4f} {fill_col[2]:.4f} rg")
        if stroke_col is not None:
            cmds.append(f"{stroke_col[0]:.4f} {stroke_col[1]:.4f} {stroke_col[2]:.4f} RG")
            sw = float(elem.attrib.get("stroke-width", "1.0"))
            cmds.append(f"{sw:.3f} w")
            da = elem.attrib.get("stroke-dasharray", "").strip()
            if da:
                nums = " ".join(x.strip() for x in da.split(",") if x.strip())
                cmds.append(f"[{nums}] 0 d")
            else:
                cmds.append("[] 0 d")
        return (fill_col is not None, stroke_col is not None)

    def finish_path(has_fill: bool, has_stroke: bool, close: bool = False) -> None:
        if has_fill and has_stroke:
            cmds.append("b" if close else "B")
        elif has_fill:
            if close:
                cmds.append("h")
            cmds.append("f")
        elif has_stroke:
            cmds.append("s" if close else "S")
        else:
            cmds.append("n")

    KAPPA = 0.5522847498

    for elem in root:
        tag = elem.tag.split("}")[-1]
        if tag == "rect":
            x = float(elem.attrib.get("x", "0"))
            y_svg = float(elem.attrib.get("y", "0"))
            w = float(elem.attrib["width"])
            h = float(elem.attrib["height"])
            rx = float(elem.attrib.get("rx", "0"))
            y = H - y_svg - h
            has_fill, has_stroke = set_paint(elem)
            if rx <= 0:
                cmds.append(f"{x:.3f} {y:.3f} {w:.3f} {h:.3f} re")
                finish_path(has_fill, has_stroke, close=False)
            else:
                r = min(rx, w / 2.0, h / 2.0)
                k = KAPPA * r
                x0, y0, x1, y1 = x, y, x + w, y + h
                cmds.append(f"{x0 + r:.3f} {y0:.3f} m")
                cmds.append(f"{x1 - r:.3f} {y0:.3f} l")
                cmds.append(f"{x1 - r + k:.3f} {y0:.3f} {x1:.3f} {y0 + r - k:.3f} {x1:.3f} {y0 + r:.3f} c")
                cmds.append(f"{x1:.3f} {y1 - r:.3f} l")
                cmds.append(f"{x1:.3f} {y1 - r + k:.3f} {x1 - r + k:.3f} {y1:.3f} {x1 - r:.3f} {y1:.3f} c")
                cmds.append(f"{x0 + r:.3f} {y1:.3f} l")
                cmds.append(f"{x0 + r - k:.3f} {y1:.3f} {x0:.3f} {y1 - r + k:.3f} {x0:.3f} {y1 - r:.3f} c")
                cmds.append(f"{x0:.3f} {y0 + r:.3f} l")
                cmds.append(f"{x0:.3f} {y0 + r - k:.3f} {x0 + r - k:.3f} {y0:.3f} {x0 + r:.3f} {y0:.3f} c")
                finish_path(has_fill, has_stroke, close=True)

        elif tag == "line":
            x1 = float(elem.attrib["x1"])
            y1 = H - float(elem.attrib["y1"])
            x2 = float(elem.attrib["x2"])
            y2 = H - float(elem.attrib["y2"])
            _, has_stroke = set_paint(elem)
            if has_stroke:
                cmds.append(f"{x1:.3f} {y1:.3f} m {x2:.3f} {y2:.3f} l S")

        elif tag == "path":
            d = elem.attrib["d"]
            has_fill, has_stroke = set_paint(elem)
            tokens = re.findall(r"([ML])\s*([-0-9.]+)\s*,\s*([-0-9.]+)", d)
            for op, xs, ys in tokens:
                px = float(xs)
                py = H - float(ys)
                cmds.append(f"{px:.3f} {py:.3f} {'m' if op == 'M' else 'l'}")
            finish_path(has_fill, has_stroke, close=False)

        elif tag == "polygon":
            pts_raw = elem.attrib["points"].strip().split()
            has_fill, has_stroke = set_paint(elem)
            for idx, pair in enumerate(pts_raw):
                xs, ys = pair.split(",")
                px = float(xs)
                py = H - float(ys)
                cmds.append(f"{px:.3f} {py:.3f} {'m' if idx == 0 else 'l'}")
            finish_path(has_fill, has_stroke, close=True)

        elif tag == "circle":
            cx = float(elem.attrib["cx"])
            cy = H - float(elem.attrib["cy"])
            r = float(elem.attrib["r"])
            k = KAPPA * r
            has_fill, has_stroke = set_paint(elem)
            cmds.append(f"{cx + r:.3f} {cy:.3f} m")
            cmds.append(f"{cx + r:.3f} {cy + k:.3f} {cx + k:.3f} {cy + r:.3f} {cx:.3f} {cy + r:.3f} c")
            cmds.append(f"{cx - k:.3f} {cy + r:.3f} {cx - r:.3f} {cy + k:.3f} {cx - r:.3f} {cy:.3f} c")
            cmds.append(f"{cx - r:.3f} {cy - k:.3f} {cx - k:.3f} {cy - r:.3f} {cx:.3f} {cy - r:.3f} c")
            cmds.append(f"{cx + k:.3f} {cy - r:.3f} {cx + r:.3f} {cy - k:.3f} {cx + r:.3f} {cy:.3f} c")
            finish_path(has_fill, has_stroke, close=True)

        elif tag == "text":
            x = float(elem.attrib["x"])
            y_svg = float(elem.attrib["y"])
            base_size = float(elem.attrib.get("font-size", "12"))
            base_bold = elem.attrib.get("font-weight", "normal") == "bold"
            base_italic = elem.attrib.get("font-style", "normal") == "italic"
            anchor = elem.attrib.get("text-anchor", "start")
            col = parse_color(elem.attrib.get("fill", "#000000")) or (0.0, 0.0, 0.0)
            transform = elem.attrib.get("transform", "")

            # Collect segments: (string, font_size, bold, italic, dy_svg)
            segs: list[tuple[str, float, bool, bool, float]] = []
            if elem.text:
                segs.append((elem.text, base_size, base_bold, base_italic, 0.0))
            for child in elem:
                ctag = child.tag.split("}")[-1]
                if ctag == "tspan":
                    csize = float(child.attrib.get("font-size", str(base_size)))
                    cbold = child.attrib.get("font-weight", "bold" if base_bold else "normal") == "bold"
                    cstyle = child.attrib.get("font-style", "italic" if base_italic else "normal")
                    citalic = cstyle == "italic"
                    cdy = float(child.attrib.get("dy", "0"))
                    if child.text:
                        segs.append((child.text, csize, cbold, citalic, cdy))
                    if child.tail:
                        segs.append((child.tail, base_size, base_bold, base_italic, 0.0))

            total_w = sum(text_width_pt(s, sz, bd) for s, sz, bd, _, _ in segs)
            offset_x = 0.0
            if anchor == "middle":
                offset_x = -0.5 * total_w
            elif anchor == "end":
                offset_x = -total_w

            cmds.append("q")
            cmds.append("/GS100 gs")
            cmds.append(f"{col[0]:.4f} {col[1]:.4f} {col[2]:.4f} rg")

            m_rot = re.match(r"rotate\(\s*-90\s+([-0-9.]+)\s+([-0-9.]+)\s*\)", transform)
            if m_rot:
                rcx = float(m_rot.group(1))
                rcy_svg = float(m_rot.group(2))
                rcy = H - rcy_svg
                # Local coords relative to rotation pivot in SVG: dx = x - rcx, dy = y_svg - rcy_svg
                dx0 = (x - rcx) + offset_x
                dy0 = y_svg - rcy_svg
                cmds.append(f"0 1 -1 0 {rcx:.3f} {rcy:.3f} cm")
                cur_x = dx0
                cur_y = -dy0
            else:
                cur_x = x + offset_x
                cur_y = H - y_svg

            for s, sz, bd, it, dy_svg in segs:
                cur_y -= dy_svg
                font_name = "/F2" if bd else ("/F3" if it else "/F1")
                esc_s = pdf_escape_winansi(s)
                cmds.append(f"BT {font_name} {sz:.2f} Tf 1 0 0 1 {cur_x:.3f} {cur_y:.3f} Tm ({esc_s}) Tj ET")
                cur_x += text_width_pt(s, sz, bd)

            cmds.append("Q")

    content_bytes = "\n".join(cmds).encode("latin1")
    compressed = zlib.compress(content_bytes)

    # Assemble minimal valid PDF 1.4
    objects: list[bytes] = []

    def add_obj(body: bytes) -> int:
        objects.append(body)
        return len(objects)

    f1_id = add_obj(b"<< /Type /Font /Subtype /Type1 /BaseFont /Times-Roman /Encoding /WinAnsiEncoding >>")
    f2_id = add_obj(b"<< /Type /Font /Subtype /Type1 /BaseFont /Times-Bold /Encoding /WinAnsiEncoding >>")
    f3_id = add_obj(b"<< /Type /Font /Subtype /Type1 /BaseFont /Times-Italic /Encoding /WinAnsiEncoding >>")

    gs_entries: list[str] = []
    for key, alpha in sorted(ext_gstates.items()):
        gid = add_obj(f"<< /Type /ExtGState /ca {alpha:.4f} /CA 1.0 >>".encode("latin1"))
        gs_entries.append(f"/{key} {gid} 0 R")
    gs_dict = "<< " + " ".join(gs_entries) + " >>"

    stream_header = f"<< /Length {len(compressed)} /Filter /FlateDecode >>\nstream\n".encode("latin1")
    stream_obj = stream_header + compressed + b"\nendstream"
    contents_id = add_obj(stream_obj)

    resources = (
        f"<< /Font << /F1 {f1_id} 0 R /F2 {f2_id} 0 R /F3 {f3_id} 0 R >> "
        f"/ExtGState {gs_dict} >>"
    )
    # Reserve pages_id after page_id
    pages_id = len(objects) + 2
    page_body = (
        f"<< /Type /Page /Parent {pages_id} 0 R "
        f"/MediaBox [0 0 {W:.2f} {H:.2f}] "
        f"/Resources {resources} "
        f"/Contents {contents_id} 0 R >>"
    ).encode("latin1")
    page_id = add_obj(page_body)
    actual_pages_id = add_obj(f"<< /Type /Pages /Kids [{page_id} 0 R] /Count 1 >>".encode("latin1"))
    assert actual_pages_id == pages_id
    catalog_id = add_obj(f"<< /Type /Catalog /Pages {pages_id} 0 R >>".encode("latin1"))

    buf = bytearray(b"%PDF-1.4\n%\xe2\xe3\xcf\xd3\n")
    offsets: list[int] = [0]
    for idx, obj in enumerate(objects, start=1):
        offsets.append(len(buf))
        buf.extend(f"{idx} 0 obj\n".encode("latin1"))
        buf.extend(obj)
        buf.extend(b"\nendobj\n")

    xref_pos = len(buf)
    buf.extend(f"xref\n0 {len(objects) + 1}\n".encode("latin1"))
    buf.extend(b"0000000000 65535 f \n")
    for off in offsets[1:]:
        buf.extend(f"{off:010d} 00000 n \n".encode("latin1"))
    buf.extend(
        f"trailer\n<< /Size {len(objects) + 1} /Root {catalog_id} 0 R >>\nstartxref\n{xref_pos}\n%%EOF\n".encode(
            "latin1"
        )
    )
    pdf_path.write_bytes(bytes(buf))


if __name__ == "__main__":
    fig_dir = Path(__file__).resolve().parent
    for name in ["fig1_partial_z_asymmetry", "fig2_hyperbola_sandwich_and_scaling"]:
        svg_p = fig_dir / f"{name}.svg"
        pdf_p = fig_dir / f"{name}.pdf"
        convert_svg_to_pdf(svg_p, pdf_p)
        print(f"Converted {svg_p.name} -> {pdf_p.name} ({pdf_p.stat().st_size:,} bytes)")
