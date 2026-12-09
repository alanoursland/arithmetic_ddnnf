"""Generate publication-quality vector SVG figures for Paper 01 directly from results/*.json."""

from __future__ import annotations

import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
RESULTS = ROOT / "results"
OUT_DIR = Path(__file__).resolve().parent


def esc(text: str) -> str:
    return (
        text.replace("&", "&amp;")
        .replace("<", "&lt;")
        .replace(">", "&gt;")
    )


def build_fig1_partial_z() -> None:
    """Two-panel plot at n = 7 (Z = 8023): (a) compiled nodes vs k, (b) DPLL decisions vs k."""
    data = json.loads((RESULTS / "partial_z_curve.json").read_text(encoding="utf-8"))
    rows = [r for r in data if r["width"] == 7 and r["k_fixed"] >= 1 and r["status"] == "ok"]

    schedules = ["lsb_first", "two_sided", "msb_first"]
    colors = {
        "lsb_first": "#1b7837",   # deep green
        "two_sided": "#2166ac",   # classic blue
        "msb_first": "#b2182b",   # crimson
    }
    dashes = {
        "lsb_first": "",
        "two_sided": "6,3",
        "msb_first": "",
    }
    markers = {
        "lsb_first": "circle",
        "two_sided": "diamond",
        "msb_first": "square",
    }
    labels = {
        "lsb_first": "LSB-first (Hensel lifting)",
        "two_sided": "Two-sided (hyperbolic strip)",
        "msb_first": "MSB-first (carry-chain blind)",
    }

    by_sched = {
        s: sorted([r for r in rows if r["schedule"] == s], key=lambda x: x["k_fixed"])
        for s in schedules
    }

    W, H = 880, 365
    svg = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" '
        f'font-family="Georgia, \'Times New Roman\', serif" font-size="12">',
        f'<rect width="{W}" height="{H}" fill="#ffffff"/>',
    ]

    def draw_panel(
        x0: float,
        y0: float,
        pw: float,
        ph: float,
        field: str,
        title: str,
        ylabel: str,
        y_ticks: list[int],
        y_min_log: float,
        y_max_log: float,
        callout: tuple[str, int, int, float, float],
    ) -> None:
        svg.append(f'<text x="{x0 + pw / 2:.1f}" y="{y0 - 14:.1f}" text-anchor="middle" font-size="13" font-weight="bold" fill="#111">{esc(title)}</text>')
        svg.append(
            f'<text x="{x0 - 54:.1f}" y="{y0 + ph / 2:.1f}" text-anchor="middle" font-size="12" fill="#222" '
            f'transform="rotate(-90 {x0 - 54:.1f} {y0 + ph / 2:.1f})">{esc(ylabel)}</text>'
        )
        svg.append(f'<text x="{x0 + pw / 2:.1f}" y="{y0 + ph + 36:.1f}" text-anchor="middle" font-size="12" fill="#222">Fixed output bits k (out of 2n = 14)</text>')

        def sx(k: float) -> float:
            return x0 + (k - 1.0) / 13.0 * pw

        def sy(val: float) -> float:
            lv = math.log10(val)
            return y0 + ph - (lv - y_min_log) / (y_max_log - y_min_log) * ph

        # Horizontal log grid
        for yt in y_ticks:
            yy = sy(yt)
            svg.append(f'<line x1="{x0:.1f}" y1="{yy:.1f}" x2="{x0 + pw:.1f}" y2="{yy:.1f}" stroke="#e6e6e6" stroke-width="1"/>')
            svg.append(f'<line x1="{x0 - 4:.1f}" y1="{yy:.1f}" x2="{x0:.1f}" y2="{yy:.1f}" stroke="#333" stroke-width="1"/>')
            svg.append(f'<text x="{x0 - 7:.1f}" y="{yy + 4:.1f}" text-anchor="end" font-size="10.5" fill="#333">{yt:,}</text>')

        # Vertical highlight at midpoint k = n = 7
        xk7 = sx(7)
        svg.append(f'<line x1="{xk7:.1f}" y1="{y0:.1f}" x2="{xk7:.1f}" y2="{y0 + ph:.1f}" stroke="#888" stroke-width="1" stroke-dasharray="3,3"/>')
        svg.append(f'<text x="{xk7 + 5:.1f}" y="{y0 + 14:.1f}" font-size="10.5" font-style="italic" fill="#555">k = n = 7</text>')

        # X ticks
        for kt in range(1, 15):
            xx = sx(kt)
            svg.append(f'<line x1="{xx:.1f}" y1="{y0 + ph:.1f}" x2="{xx:.1f}" y2="{y0 + ph + 4:.1f}" stroke="#333" stroke-width="1"/>')
            if kt in (1, 2, 4, 6, 7, 8, 10, 12, 14):
                svg.append(f'<text x="{xx:.1f}" y="{y0 + ph + 17:.1f}" text-anchor="middle" font-size="10.5" fill="#333">{kt}</text>')

        svg.append(f'<rect x="{x0:.1f}" y="{y0:.1f}" width="{pw:.1f}" height="{ph:.1f}" fill="none" stroke="#333" stroke-width="1.1"/>')

        # Curves
        for s in schedules:
            pts = [(sx(r["k_fixed"]), sy(r[field])) for r in by_sched[s]]
            d_str = " ".join(f"{'M' if i == 0 else 'L'}{px:.1f},{py:.1f}" for i, (px, py) in enumerate(pts))
            dash_attr = f' stroke-dasharray="{dashes[s]}"' if dashes[s] else ""
            svg.append(f'<path d="{d_str}" fill="none" stroke="{colors[s]}" stroke-width="2.1"{dash_attr}/>')
            for px, py in pts:
                if markers[s] == "circle":
                    svg.append(f'<circle cx="{px:.1f}" cy="{py:.1f}" r="3.1" fill="{colors[s]}" stroke="#fff" stroke-width="0.8"/>')
                elif markers[s] == "square":
                    svg.append(f'<rect x="{px - 2.8:.1f}" y="{py - 2.8:.1f}" width="5.6" height="5.6" fill="{colors[s]}" stroke="#fff" stroke-width="0.8"/>')
                else:
                    svg.append(
                        f'<polygon points="{px:.1f},{py - 3.8:.1f} {px + 3.8:.1f},{py:.1f} {px:.1f},{py + 3.8:.1f} {px - 3.8:.1f},{py:.1f}" '
                        f'fill="{colors[s]}" stroke="#fff" stroke-width="0.8"/>'
                    )

        # Bracket at k = 7 placed cleanly in whitespace with leader line to box
        text_lbl, v_lo, v_hi, box_x, box_y = callout
        y_lo = sy(v_lo)
        y_hi = sy(v_hi)
        xa = xk7 + 8
        svg.append(f'<line x1="{xa:.1f}" y1="{y_hi:.1f}" x2="{xa:.1f}" y2="{y_lo:.1f}" stroke="#444" stroke-width="1.2"/>')
        svg.append(f'<line x1="{xa - 3:.1f}" y1="{y_hi:.1f}" x2="{xa + 3:.1f}" y2="{y_hi:.1f}" stroke="#444" stroke-width="1.2"/>')
        svg.append(f'<line x1="{xa - 3:.1f}" y1="{y_lo:.1f}" x2="{xa + 3:.1f}" y2="{y_lo:.1f}" stroke="#444" stroke-width="1.2"/>')
        ymid = 0.5 * (y_lo + y_hi)
        svg.append(f'<line x1="{xa + 3:.1f}" y1="{ymid:.1f}" x2="{box_x:.1f}" y2="{box_y + 10:.1f}" stroke="#777" stroke-width="0.9" stroke-dasharray="2,2"/>')
        svg.append(f'<rect x="{box_x:.1f}" y="{box_y:.1f}" width="136" height="20" rx="3" fill="#fff8f8" stroke="#d9b3b3" stroke-width="0.9"/>')
        svg.append(f'<text x="{box_x + 68:.1f}" y="{box_y + 14:.1f}" text-anchor="middle" font-size="10.5" font-weight="bold" fill="#8b0000">{esc(text_lbl)}</text>')

    draw_panel(
        x0=76,
        y0=46,
        pw=330,
        ph=235,
        field="nodes",
        title="(a) Compiled Representation Size (d-DNNF Nodes)",
        ylabel="Compiled d-DNNF nodes (log scale)",
        y_ticks=[200, 500, 1000, 2000, 5000, 10000, 20000],
        y_min_log=math.log10(160),
        y_max_log=math.log10(26000),
        callout=("1.16x nodes (543 vs 468)", 468, 543, 256.0, 118.0),
    )

    draw_panel(
        x0=502,
        y0=46,
        pw=330,
        ph=235,
        field="decisions",
        title="(b) Top-Down Search Cost (DPLL Decisions)",
        ylabel="DPLL branching decisions (log scale)",
        y_ticks=[50, 100, 200, 500, 1000, 2000, 5000, 10000],
        y_min_log=math.log10(35),
        y_max_log=math.log10(11500),
        callout=("80x decisions (5,026 vs 63)", 63, 5026, 684.0, 82.0),
    )

    # Shared bottom legend
    leg_y = 345
    leg_xs = [125, 370, 625]
    for s, lx in zip(schedules, leg_xs):
        dash_attr = f' stroke-dasharray="{dashes[s]}"' if dashes[s] else ""
        svg.append(f'<line x1="{lx}" y1="{leg_y - 4}" x2="{lx + 24}" y2="{leg_y - 4}" stroke="{colors[s]}" stroke-width="2.2"{dash_attr}/>')
        px, py = lx + 12, leg_y - 4
        if markers[s] == "circle":
            svg.append(f'<circle cx="{px}" cy="{py}" r="3.2" fill="{colors[s]}"/>')
        elif markers[s] == "square":
            svg.append(f'<rect x="{px - 2.8}" y="{py - 2.8}" width="5.6" height="5.6" fill="{colors[s]}"/>')
        else:
            svg.append(f'<polygon points="{px},{py - 3.8} {px + 3.8},{py} {px},{py + 3.8} {px - 3.8},{py}" fill="{colors[s]}"/>')
        svg.append(f'<text x="{lx + 30}" y="{leg_y}" font-size="11.5" fill="#222">{esc(labels[s])}</text>')

    svg.append("</svg>")
    (OUT_DIR / "fig1_partial_z_asymmetry.svg").write_text("\n".join(svg), encoding="utf-8")


def build_fig2_geometry_and_scaling() -> None:
    """Two-panel figure: (a) Secant/tangent hyperbola sandwich on odd lattice, (b) 36-56 bit exclusion scaling."""
    W, H = 880, 360
    svg = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" '
        f'font-family="Georgia, \'Times New Roman\', serif" font-size="12">',
        f'<rect width="{W}" height="{H}" fill="#ffffff"/>',
    ]

    # ------------------------------------------------------------------
    # Panel (a): Odd-Lattice Convex Sandwich Schematic
    # ------------------------------------------------------------------
    x0, y0, pw, ph = 66.0, 46.0, 340.0, 240.0
    svg.append(f'<text x="{x0 + pw / 2:.1f}" y="{y0 - 14:.1f}" text-anchor="middle" font-size="13" font-weight="bold" fill="#111">(a) Odd-Lattice Convex Sandwich (Schematic)</text>')

    t_min, t_max = 1.6, 6.4
    t0, tm, t1 = 2.0, 4.0, 6.0
    y_min, y_max = 1.75, 5.30

    def f_curve(t: float) -> float:
        return 11.4 / (t + 0.45) + 0.32

    def g_curve(t: float) -> float:
        return f_curve(t) - 0.34

    def g_deriv(t: float) -> float:
        return -11.4 / ((t + 0.45) ** 2)

    f0, f1 = f_curve(t0), f_curve(t1)
    slope_U = (f1 - f0) / (t1 - t0)

    def U_line(t: float) -> float:
        return f0 + slope_U * (t - t0)

    gm = g_curve(tm)
    slope_L = g_deriv(tm)

    def L_line(t: float) -> float:
        return gm + slope_L * (t - tm)

    def sx_a(t: float) -> float:
        return x0 + (t - t_min) / (t_max - t_min) * pw

    def sy_a(y: float) -> float:
        return y0 + ph - (y - y_min) / (y_max - y_min) * ph

    # Integer horizontal lattice lines s = 2, 3, 4, 5
    for s_int in [2, 3, 4, 5]:
        yy = sy_a(s_int)
        svg.append(f'<line x1="{x0:.1f}" y1="{yy:.1f}" x2="{x0 + pw:.1f}" y2="{yy:.1f}" stroke="#e2e2e2" stroke-width="1"/>')
        svg.append(f'<text x="{x0 - 8:.1f}" y="{yy + 4:.1f}" text-anchor="end" font-size="10.5" fill="#444">s = {s_int}</text>')

    # Vertical block boundaries t_0, t_m, t_1 using SVG tspan subscripts
    for tv, sub in [(t0, "0"), (tm, "m"), (t1, "1")]:
        xx = sx_a(tv)
        svg.append(f'<line x1="{xx:.1f}" y1="{y0:.1f}" x2="{xx:.1f}" y2="{y0 + ph:.1f}" stroke="#cccccc" stroke-width="1" stroke-dasharray="3,3"/>')
        svg.append(
            f'<text x="{xx:.1f}" y="{y0 + ph + 17:.1f}" text-anchor="middle" font-size="11.5" font-style="italic" fill="#222">'
            f't<tspan dy="3" font-size="8.5" font-style="normal">{sub}</tspan></text>'
        )

    svg.append(f'<text x="{x0 + pw / 2:.1f}" y="{y0 + ph + 38:.1f}" text-anchor="middle" font-size="12" fill="#222">Odd candidate index t  (divisor d = 2t + 1)</text>')
    svg.append(
        f'<text x="{x0 - 46:.1f}" y="{y0 + ph / 2:.1f}" text-anchor="middle" font-size="12" fill="#222" '
        f'transform="rotate(-90 {x0 - 46:.1f} {y0 + ph / 2:.1f})">Cofactor index s</text>'
    )

    N_steps = 60
    ts_block = [t0 + (t1 - t0) * i / N_steps for i in range(N_steps + 1)]
    poly_sandwich = (
        [(sx_a(t), sy_a(U_line(t))) for t in ts_block]
        + [(sx_a(t), sy_a(max(L_line(t), y_min))) for t in reversed(ts_block)]
    )
    svg.append(
        '<polygon points="'
        + " ".join(f"{px:.1f},{py:.1f}" for px, py in poly_sandwich)
        + '" fill="#fde0dd" fill-opacity="0.55" stroke="none"/>'
    )

    poly_strip = (
        [(sx_a(t), sy_a(f_curve(t))) for t in ts_block]
        + [(sx_a(t), sy_a(max(g_curve(t), y_min))) for t in reversed(ts_block)]
    )
    svg.append(
        '<polygon points="'
        + " ".join(f"{px:.1f},{py:.1f}" for px, py in poly_strip)
        + '" fill="#c7e9ef" fill-opacity="0.80" stroke="none"/>'
    )

    ts_full = [1.75 + (6.25 - 1.75) * i / 80 for i in range(81)]
    # Also clip g_curve to stay inside the plot box (y >= y_min)
    ts_full_g = [t for t in ts_full if g_curve(t) >= y_min]
    d_f = " ".join(f"{'M' if i == 0 else 'L'}{sx_a(t):.1f},{sy_a(f_curve(t)):.1f}" for i, t in enumerate(ts_full))
    d_g = " ".join(f"{'M' if i == 0 else 'L'}{sx_a(t):.1f},{sy_a(g_curve(t)):.1f}" for i, t in enumerate(ts_full_g))
    svg.append(f'<path d="{d_f}" fill="none" stroke="#08519c" stroke-width="2.0"/>')
    svg.append(f'<path d="{d_g}" fill="none" stroke="#2b8cbe" stroke-width="1.8"/>')

    svg.append(
        f'<line x1="{sx_a(t0):.1f}" y1="{sy_a(U_line(t0)):.1f}" '
        f'x2="{sx_a(t1):.1f}" y2="{sy_a(U_line(t1)):.1f}" '
        f'stroke="#b2182b" stroke-width="2.2" stroke-dasharray="6,3"/>'
    )
    # Clip tangent line segment [t0, t1] so it stays strictly inside the plot box (y >= y_min)
    t_end_L = t1 if L_line(t1) >= y_min else tm + (y_min - gm) / slope_L
    svg.append(
        f'<line x1="{sx_a(t0):.1f}" y1="{sy_a(L_line(t0)):.1f}" '
        f'x2="{sx_a(t_end_L):.1f}" y2="{sy_a(L_line(t_end_L)):.1f}" '
        f'stroke="#1b7837" stroke-width="2.2" stroke-dasharray="5,3"/>'
    )

    for tp, yp, col in [(t0, f0, "#b2182b"), (t1, f1, "#b2182b"), (tm, gm, "#1b7837")]:
        svg.append(f'<circle cx="{sx_a(tp):.1f}" cy="{sy_a(yp):.1f}" r="3.4" fill="{col}" stroke="#fff" stroke-width="0.9"/>')

    for ti in [2, 3, 4, 5, 6]:
        for si in [2, 3, 4, 5]:
            below = si <= L_line(ti)
            col = "#555555" if below else "#bbbbbb"
            fill = "#555555" if below else "#ffffff"
            svg.append(f'<circle cx="{sx_a(ti):.1f}" cy="{sy_a(si):.1f}" r="2.7" fill="{fill}" stroke="{col}" stroke-width="1.1"/>')

    svg.append(f'<rect x="{x0:.1f}" y="{y0:.1f}" width="{pw:.1f}" height="{ph:.1f}" fill="none" stroke="#333" stroke-width="1.1"/>')

    svg.append(f'<text x="{sx_a(3.45):.1f}" y="{sy_a(U_line(3.45)) - 9:.1f}" font-size="11" font-weight="bold" fill="#b2182b">Secant U(t) &gt;= f(t)</text>')
    svg.append(f'<text x="{sx_a(2.06):.1f}" y="{sy_a(2.42):.1f}" font-size="11" font-weight="bold" fill="#1b7837">Tangent L(t) &lt;= g(t)</text>')
    svg.append(f'<text x="{sx_a(4.25):.1f}" y="{sy_a(4.82):.1f}" font-size="10.5" font-weight="bold" fill="#08519c">Hyperbola strip [g(t), f(t)]</text>')
    svg.append(f'<text x="{sx_a(4.25):.1f}" y="{sy_a(4.53):.1f}" font-size="10.2" fill="#444">(vertical gap 1 / (2t + 1))</text>')

    # ------------------------------------------------------------------
    # Panel (b): Empirical 36-56 bit exclusion & terminal-block scaling
    # ------------------------------------------------------------------
    opt_data = json.loads((RESULTS / "geometry_scaling_optimized.json").read_text(encoding="utf-8"))
    audit_data = json.loads((RESULTS / "curvature_constant_audit.json").read_text(encoding="utf-8"))

    opt_rows = sorted([r for r in opt_data if r["label"] == "opt_L24_C8"], key=lambda r: r["product_bits"])
    hist_map = {
        r["product_bits"]: r["blocks_per_cube_root"]
        for r in audit_data["historical"]
        if r["label"] == "opt_L24_C8"
    }

    bx0, by0, bpw, bph = 502.0, 46.0, 330.0, 240.0
    svg.append(f'<text x="{bx0 + bpw / 2:.1f}" y="{by0 - 14:.1f}" text-anchor="middle" font-size="13" font-weight="bold" fill="#111">(b) Empirical Exclusion Scaling (36–56 Product Bits)</text>')
    svg.append(f'<text x="{bx0 + bpw / 2:.1f}" y="{by0 + bph + 38:.1f}" text-anchor="middle" font-size="12" fill="#222">Semiprime product bit-length (2n)</text>')
    svg.append(
        f'<text x="{bx0 - 44:.1f}" y="{by0 + bph / 2:.1f}" text-anchor="middle" font-size="12" fill="#222" '
        f'transform="rotate(-90 {bx0 - 44:.1f} {by0 + bph / 2:.1f})">Normalized ratio (linear scale)</text>'
    )

    def sx_b(bits: float) -> float:
        return bx0 + (bits - 36.0) / 20.0 * bpw

    y_b_max = 1.20

    def sy_b(val: float) -> float:
        return by0 + bph - (val / y_b_max) * bph

    for yt in [0.0, 0.2, 0.4, 0.6, 0.8, 1.0, 1.2]:
        yy = sy_b(yt)
        svg.append(f'<line x1="{bx0:.1f}" y1="{yy:.1f}" x2="{bx0 + bpw:.1f}" y2="{yy:.1f}" stroke="#e6e6e6" stroke-width="1"/>')
        svg.append(f'<line x1="{bx0 - 4:.1f}" y1="{yy:.1f}" x2="{bx0:.1f}" y2="{yy:.1f}" stroke="#333" stroke-width="1"/>')
        svg.append(f'<text x="{bx0 - 7:.1f}" y="{yy + 4:.1f}" text-anchor="end" font-size="11" fill="#333">{yt:.1f}</text>')

    for bt in [36, 40, 44, 48, 52, 56]:
        xx = sx_b(bt)
        svg.append(f'<line x1="{xx:.1f}" y1="{by0 + bph:.1f}" x2="{xx:.1f}" y2="{by0 + bph + 4:.1f}" stroke="#333" stroke-width="1"/>')
        svg.append(f'<text x="{xx:.1f}" y="{by0 + bph + 17:.1f}" text-anchor="middle" font-size="11" fill="#333">{bt}</text>')

    # Heuristic reference line 1.0748
    yh = sy_b(1.0748)
    svg.append(f'<line x1="{bx0:.1f}" y1="{yh:.1f}" x2="{bx0 + bpw:.1f}" y2="{yh:.1f}" stroke="#666" stroke-width="1.2" stroke-dasharray="4,3"/>')
    svg.append(f'<text x="{bx0 + 8:.1f}" y="{yh - 6:.1f}" font-size="10.3" fill="#444">Poisson heuristic 1.075</text>')

    # Curve 1: D / a^(1/3)
    pts_D = [(sx_b(r["product_bits"]), sy_b(hist_map[r["product_bits"]])) for r in opt_rows]
    d_D = " ".join(f"{'M' if i == 0 else 'L'}{px:.1f},{py:.1f}" for i, (px, py) in enumerate(pts_D))
    svg.append(f'<path d="{d_D}" fill="none" stroke="#2166ac" stroke-width="2.2"/>')
    for px, py in pts_D:
        svg.append(f'<circle cx="{px:.1f}" cy="{py:.1f}" r="3.3" fill="#2166ac" stroke="#fff" stroke-width="0.9"/>')

    # Curve 2: Unexcluded fraction direct / oddX
    pts_unex = [(sx_b(r["product_bits"]), sy_b(r["direct_checks"] / r["odd_candidates"])) for r in opt_rows]
    d_unex = " ".join(f"{'M' if i == 0 else 'L'}{px:.1f},{py:.1f}" for i, (px, py) in enumerate(pts_unex))
    svg.append(f'<path d="{d_unex}" fill="none" stroke="#b2182b" stroke-width="2.2"/>')
    for px, py in pts_unex:
        svg.append(f'<rect x="{px - 2.9:.1f}" y="{py - 2.9:.1f}" width="5.8" height="5.8" fill="#b2182b" stroke="#fff" stroke-width="0.9"/>')

    # Endpoint value annotations placed cleanly above/below curves without overlap
    svg.append(f'<text x="{sx_b(55.6):.1f}" y="{sy_b(0.21):.1f}" text-anchor="end" font-size="10.5" font-weight="bold" fill="#b2182b">0.087 (91.3% pruned)</text>')
    svg.append(
        f'<text x="{sx_b(56) - 6:.1f}" y="{sy_b(1.0703) + 16:.1f}" text-anchor="end" font-size="10.5" font-weight="bold" fill="#2166ac">'
        f'D / a<tspan dy="-4" font-size="8">1/3</tspan><tspan dy="4"> = 1.070</tspan></text>'
    )

    svg.append(f'<rect x="{bx0:.1f}" y="{by0:.1f}" width="{bpw:.1f}" height="{bph:.1f}" fill="none" stroke="#333" stroke-width="1.1"/>')

    # Legend placed cleanly in open center-right whitespace (bits 43..55, ratio 0.48..0.75)
    lx, ly = bx0 + 106.0, by0 + 118.0
    svg.append(f'<rect x="{lx - 6:.1f}" y="{ly - 15:.1f}" width="214" height="44" rx="3" fill="#ffffff" fill-opacity="0.95" stroke="#ddd" stroke-width="0.9"/>')
    svg.append(f'<line x1="{lx}" y1="{ly - 3}" x2="{lx + 20}" y2="{ly - 3}" stroke="#2166ac" stroke-width="2.2"/>')
    svg.append(f'<circle cx="{lx + 10}" cy="{ly - 3}" r="3.2" fill="#2166ac"/>')
    svg.append(
        f'<text x="{lx + 26}" y="{ly + 1}" font-size="10.8" fill="#222">'
        f'Terminal blocks D / a<tspan dy="-4" font-size="8">1/3</tspan></text>'
    )

    svg.append(f'<line x1="{lx}" y1="{ly + 16}" x2="{lx + 20}" y2="{ly + 16}" stroke="#b2182b" stroke-width="2.2"/>')
    svg.append(f'<rect x="{lx + 7.2:.1f}" y="{ly + 13.2:.1f}" width="5.6" height="5.6" fill="#b2182b"/>')
    svg.append(f'<text x="{lx + 26}" y="{ly + 20}" font-size="10.8" fill="#222">Unexcluded fraction (direct / oddX)</text>')

    svg.append("</svg>")
    (OUT_DIR / "fig2_hyperbola_sandwich_and_scaling.svg").write_text("\n".join(svg), encoding="utf-8")


if __name__ == "__main__":
    build_fig1_partial_z()
    build_fig2_geometry_and_scaling()
    print("Generated fig1_partial_z_asymmetry.svg and fig2_hyperbola_sandwich_and_scaling.svg")
