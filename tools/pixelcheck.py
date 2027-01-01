"""Pure-stdlib PNG decoding and pixel-level composited contrast sampling."""
from __future__ import annotations

import math
from statistics import median
import struct
import zlib

import policy

_PNG_SIG = b"\x89PNG\r\n\x1a\n"


def _paeth(a: int, b: int, c: int) -> int:
    p = a + b - c
    pa, pb, pc = abs(p - a), abs(p - b), abs(p - c)
    if pa <= pb and pa <= pc:
        return a
    if pb <= pc:
        return b
    return c


def decode_png(data: bytes) -> tuple[int, int, bytes]:
    """Decode an 8-bit non-interlaced RGB or RGBA PNG into (width, height, rgb_bytes)."""
    if not data.startswith(_PNG_SIG):
        raise ValueError("Not a PNG image")
    pos = len(_PNG_SIG)
    width = height = bit_depth = color_type = interlace = None
    idat = bytearray()
    while pos + 8 <= len(data):
        length, kind = struct.unpack(">I4s", data[pos:pos + 8])
        pos += 8
        chunk = data[pos:pos + length]
        pos += length + 4  # skip CRC
        if kind == b"IHDR":
            width, height, bit_depth, color_type, comp, flt, interlace = struct.unpack(">IIBBBBB", chunk)
            if comp != 0 or flt != 0:
                raise ValueError("Unsupported PNG compression or filter method")
        elif kind == b"IDAT":
            idat.extend(chunk)
        elif kind == b"IEND":
            break
    if width is None or height is None:
        raise ValueError("Missing PNG IHDR chunk")
    if bit_depth != 8 or color_type not in (2, 6) or interlace != 0:
        raise ValueError(f"Unsupported PNG format (bit_depth={bit_depth}, color_type={color_type}, interlace={interlace})")
    bpp = 3 if color_type == 2 else 4
    stride = width * bpp
    raw = zlib.decompress(idat)
    expected = height * (stride + 1)
    if len(raw) != expected:
        raise ValueError("Corrupt PNG scanline length")

    recon = bytearray(height * stride)
    rows = memoryview(recon)
    low = high = 0
    sub_shifts = None
    prev = None
    src = 0
    for y in range(height):
        flt = raw[src]
        src += 1
        row_start = y * stride
        prev_start = row_start - stride
        if flt == 2 and y > 0:
            # Up adds each byte modulo 256. Summing only the low seven bits
            # prevents carries between bytes; XOR restores the high bits.
            if not high:
                low = int.from_bytes(b"\x7f" * stride, "big")
                high = int.from_bytes(b"\x80" * stride, "big")
            if prev is None:
                prev = int.from_bytes(recon[prev_start:row_start], "big")
            row = int.from_bytes(raw[src:src + stride], "big")
            prev = ((row & low) + (prev & low)) ^ ((row ^ prev) & high)
            rows[row_start:row_start + stride] = prev.to_bytes(stride, "big")
            src += stride
            continue
        if flt == 1:
            # Hillis-Steele byte-lane prefix sum (mod 256) in O(log width) big-int ops.
            if not high:
                low = int.from_bytes(b"\x7f" * stride, "big")
                high = int.from_bytes(b"\x80" * stride, "big")
            if sub_shifts is None:
                sub_shifts = []
                step = 1
                while step < width:
                    sub_shifts.append(step * bpp * 8)
                    step <<= 1
            v = int.from_bytes(raw[src:src + stride], "big")
            for sh in sub_shifts:
                s = v >> sh
                v = ((v & low) + (s & low)) ^ ((v ^ s) & high)
            prev = v
            rows[row_start:row_start + stride] = v.to_bytes(stride, "big")
            src += stride
            continue
        prev = None
        # Up on the first row has an implicit all-zero previous row.
        if flt == 0 or flt == 2:
            recon[row_start:row_start + stride] = raw[src:src + stride]
            src += stride
            continue
        if flt == 3:
            if y == 0:
                for x in range(bpp):
                    recon[row_start + x] = raw[src + x]
                for x in range(bpp, stride):
                    recon[row_start + x] = (raw[src + x] + (recon[row_start + x - bpp] >> 1)) & 0xFF
            else:
                for x in range(bpp):
                    recon[row_start + x] = (raw[src + x] + (recon[prev_start + x] >> 1)) & 0xFF
                for x in range(bpp, stride):
                    a = recon[row_start + x - bpp]
                    b = recon[prev_start + x]
                    recon[row_start + x] = (raw[src + x] + ((a + b) >> 1)) & 0xFF
            src += stride
            continue
        if flt == 4:
            if y == 0:
                for x in range(bpp):
                    recon[row_start + x] = raw[src + x]
                for x in range(bpp, stride):
                    recon[row_start + x] = (raw[src + x] + recon[row_start + x - bpp]) & 0xFF
            else:
                for x in range(bpp):
                    recon[row_start + x] = (raw[src + x] + recon[prev_start + x]) & 0xFF
                for x in range(bpp, stride):
                    rpos = row_start + x
                    ppos = prev_start + x
                    a = recon[rpos - bpp]
                    b = recon[ppos]
                    c = recon[ppos - bpp]
                    p = a + b - c
                    pa = p - a if p >= a else a - p
                    pb = p - b if p >= b else b - p
                    pc = p - c if p >= c else c - p
                    pr = a if (pa <= pb and pa <= pc) else (b if pb <= pc else c)
                    recon[rpos] = (raw[src + x] + pr) & 0xFF
            src += stride
            continue
        raise ValueError(f"Unsupported PNG filter byte {flt}")

    rows.release()
    if bpp == 3:
        return width, height, bytes(recon)

    # Fast path for fully opaque RGBA screenshots (all alpha == 255).
    if recon[3::4] == b"\xff" * (width * height):
        del recon[3::4]
        return width, height, bytes(recon)

    # Composite RGBA over white so downstream luminance math always gets opaque RGB.
    rgb = bytearray(width * height * 3)
    j = 0
    for i in range(0, len(recon), 4):
        r, g, b, a = recon[i], recon[i + 1], recon[i + 2], recon[i + 3]
        if a == 255:
            rgb[j], rgb[j + 1], rgb[j + 2] = r, g, b
        elif a == 0:
            rgb[j], rgb[j + 1], rgb[j + 2] = 255, 255, 255
        else:
            rgb[j] = round(255 + (r - 255) * a / 255)
            rgb[j + 1] = round(255 + (g - 255) * a / 255)
            rgb[j + 2] = round(255 + (b - 255) * a / 255)
        j += 3
    return width, height, bytes(rgb)


def _parse_hex(value: str) -> tuple[int, int, int, int]:
    raw = value.lstrip("#")
    if len(raw) == 6:
        return int(raw[0:2], 16), int(raw[2:4], 16), int(raw[4:6], 16), 255
    if len(raw) == 8:
        return int(raw[0:2], 16), int(raw[2:4], 16), int(raw[4:6], 16), int(raw[6:8], 16)
    raise ValueError(f"Expected #RRGGBB or #RRGGBBAA, got {value!r}")


def _over(fg: tuple[int, int, int, int], bg: tuple[int, int, int]) -> tuple[float, float, float]:
    a = fg[3] / 255
    return (
        bg[0] + (fg[0] - bg[0]) * a,
        bg[1] + (fg[1] - bg[1]) * a,
        bg[2] + (fg[2] - bg[2]) * a,
    )


def contrast_floor(text_px: float, weight: float, limits: dict) -> float:
    large = (text_px >= limits["large_pt"] * 4 / 3
             or text_px >= limits["bold_pt"] * 4 / 3 and weight >= limits["bold_weight"])
    return float(limits["ui_ratio"] if large else limits["text_ratio"])


def shown_ratio(ratio: float, limits: dict) -> str:
    value = round(ratio, 2)
    for limit in (limits["ui_ratio"], limits["text_ratio"]):
        if ratio < limit <= value:
            return f"<{limit:g}:1"
    return f"{value:.2f}:1"


def _box_coords(width: int, height: int, rect: dict, dpr: float, margin: int = 0, *, inset: bool = True) -> tuple[int, int, int, int] | None:
    x0 = max(0, math.floor((rect["x"] - margin) * dpr))
    y0 = max(0, math.floor((rect["y"] - margin) * dpr))
    x1 = min(width, math.ceil((rect["x"] + rect["w"] + margin) * dpr))
    y1 = min(height, math.ceil((rect["y"] + rect["h"] + margin) * dpr))
    if x1 <= x0 or y1 <= y0:
        return None
    if inset and margin == 0 and (x1 - x0) >= 4 and (y1 - y0) >= 4:
        x0 += 1
        y0 += 1
        x1 -= 1
        y1 -= 1
    return x0, y0, x1, y1


def _sample_points(x0: int, y0: int, x1: int, y1: int, max_samples: int = 400) -> list[tuple[int, int]]:
    w, h = x1 - x0, y1 - y0
    total = w * h
    if total <= max_samples:
        return [(x, y) for y in range(y0, y1) for x in range(x0, x1)]
    step = math.sqrt(total / max_samples)
    nx = max(1, min(w, round(w / step)))
    ny = max(1, min(h, round(h / step)))
    xs = [x0 + round((i + 0.5) * (w - 1) / max(1, nx)) if nx > 1 else (x0 + x1) // 2 for i in range(nx)]
    ys = [y0 + round((j + 0.5) * (h - 1) / max(1, ny)) if ny > 1 else (y0 + y1) // 2 for j in range(ny)]
    return [(x, y) for y in ys for x in xs]


def _rounded_row_span(y: int, x0: int, x1: int, dpr: float, rounded_box: dict) -> tuple[int, int]:
    """Return the pixel [rx0, rx1) strictly inside a field's inset rounded padding curve."""
    margin = 2.0
    cy = (y + 0.5) / dpr
    bx, by, bw, bh = rounded_box["x"], rounded_box["y"], rounded_box["w"], rounded_box["h"]
    (tlx, tly), (trx, try_), (blx, bly), (brx, bry) = rounded_box["radii"]
    bT, bR, bB, bL = rounded_box["borders"]
    rx0, rx1 = x0, x1
    for rx, ry, active, dy, b_edge in (
        (tlx, tly, tlx > 0 and tly > 0 and cy < by + tly, (by + tly) - cy, bT),
        (blx, bly, blx > 0 and bly > 0 and cy > by + bh - bly, cy - (by + bh - bly), bB),
    ):
        if not active:
            continue
        rx_in = rx - bL - margin
        ry_in = ry - b_edge - margin
        if rx_in <= 0 or ry_in <= 0 or dy >= ry_in:
            bound = bx + rx
        else:
            bound = (bx + rx) - rx_in * math.sqrt(max(0.0, 1.0 - (dy / ry_in) ** 2))
        rx0 = max(rx0, math.ceil(bound * dpr - 0.5))
    for rx, ry, active, dy, b_edge in (
        (trx, try_, trx > 0 and try_ > 0 and cy < by + try_, (by + try_) - cy, bT),
        (brx, bry, brx > 0 and bry > 0 and cy > by + bh - bry, cy - (by + bh - bry), bB),
    ):
        if not active:
            continue
        rx_in = rx - bR - margin
        ry_in = ry - b_edge - margin
        if rx_in <= 0 or ry_in <= 0 or dy >= ry_in:
            bound = bx + bw - rx
        else:
            bound = (bx + bw - rx) + rx_in * math.sqrt(max(0.0, 1.0 - (dy / ry_in) ** 2))
        rx1 = min(rx1, math.floor(bound * dpr - 0.5) + 1)
    return rx0, rx1


def sample_box_contrast(
    bg_img: tuple[int, int, bytes] | bytes,
    fg_hex: str,
    rect: dict,
    *,
    dpr: float = 1.0,
    fg_img: tuple[int, int, bytes] | bytes | None = None,
    ink_imgs: tuple[tuple[int, int, bytes], tuple[int, int, bytes]] | None = None,
    rounded_box: dict | None = None,
) -> dict | None:
    """Read hidden-ink backgrounds or estimate contrast from the original stroke pixels."""
    width, height, bg_rgb = decode_png(bg_img) if isinstance(bg_img, (bytes, bytearray)) else bg_img
    coords = _box_coords(width, height, rect, dpr, inset=ink_imgs is None)
    if coords is None:
        return None
    x0, y0, x1, y1 = coords
    if ink_imgs is not None:
        dark, light = ink_imgs
        if dark[:2] != (width, height) or light[:2] != (width, height):
            return None
        black, white = dark[2], light[2]
        # A very narrow stroke can fall entirely between grid points.
        pts = ((x, y) for y in range(y0, y1) for x in range(x0, x1))
    else:
        pts = _sample_points(x0, y0, x1, y1)

    fg_bytes = None
    if fg_img is not None:
        fw, fh, fg_bytes = decode_png(fg_img) if isinstance(fg_img, (bytes, bytearray)) else fg_img
        if fw != width or fh != height:
            return None
        stroke_samples = []
        lum_cache: dict[tuple[int, int, int], float] = {}
        bw, bh = x1 - x0, y1 - y0
        deltas = bytearray(bw * bh)
        bg_mv = memoryview(bg_rgb)
        fg_mv = memoryview(fg_bytes)
        stride = width * 3
        x0b, x1b = x0 * 3, x1 * 3
        for yy in range(bh):
            y = y0 + yy
            if rounded_box is not None:
                rx0, rx1 = _rounded_row_span(y, x0, x1, dpr, rounded_box)
                if rx1 <= rx0:
                    continue
            else:
                rx0, rx1 = x0, x1
            row_off = y * stride
            r0, r1 = row_off + rx0 * 3, row_off + rx1 * 3
            if bg_mv[r0:r1] == fg_mv[r0:r1]:
                continue
            d_row = yy * bw
            for xx in range(rx0 - x0, rx1 - x0):
                idx = row_off + (x0 + xx) * 3
                br, bg, bb = bg_rgb[idx], bg_rgb[idx + 1], bg_rgb[idx + 2]
                fr, fg, fb = fg_bytes[idx], fg_bytes[idx + 1], fg_bytes[idx + 2]
                d = max(abs(fr - br), abs(fg - bg), abs(fb - bb))
                deltas[d_row + xx] = d
                if d >= 12:
                    bkey = (br, bg, bb)
                    bl = lum_cache.get(bkey)
                    if bl is None:
                        bl = lum_cache[bkey] = policy.luminance(bkey)
                    fkey = (fr, fg, fb)
                    fl = lum_cache.get(fkey)
                    if fl is None:
                        fl = lum_cache[fkey] = policy.luminance(fkey)
                    stroke_samples.append((xx, yy, policy.luminance_ratio(fl, bl), bkey, bl))
        if stroke_samples:
            # Drop interior 1-pixel anti-aliased ramp fringes along the 4 pixel axes
            # so grayscale AA halos do not dominate narrow glyph strokes.
            non_ramp = []
            for xx, yy, ratio, bkey, bl in stroke_samples:
                d = deltas[yy * bw + xx]
                ramp = False
                for dx, dy in ((1, 0), (0, 1), (1, 1), (1, -1)):
                    px, py = xx - dx, yy - dy
                    nx, ny = xx + dx, yy + dy
                    if 0 <= px < bw and 0 <= py < bh and 0 <= nx < bw and 0 <= ny < bh:
                        dp = deltas[py * bw + px]
                        dn = deltas[ny * bw + nx]
                        if (dp < d - 4 and d + 4 < dn) or (dn < d - 4 and d + 4 < dp):
                            ramp = True
                            break
                if not ramp:
                    non_ramp.append((ratio, bkey, bl))
            pool = non_ramp or [(ratio, bkey, bl) for _, _, ratio, bkey, bl in stroke_samples]
            # The upper half estimates core glyph ink rather than anti-aliased fringes.
            pool.sort(key=lambda item: item[0])
            core = pool[len(pool) // 2:]
            min_core, worst_core_bg, _ = core[0]
            lums = [bl for _, _, bl in pool]
            return {
                "min_ratio": min_core,
                "median_ratio": median(cr for cr, _, _ in core),
                "worst_bg": f"#{worst_core_bg[0]:02x}{worst_core_bg[1]:02x}{worst_core_bg[2]:02x}",
                "bg_spread": round(max(lums) - min(lums), 4),
                "samples_n": len(core),
                "mode": "fg_diff",
            }

    # Faint strokes must use the rendered low delta, never the uncomposited source.
    fg_rgba = _parse_hex(fg_hex) if fg_bytes is None else None
    solid = policy.luminance(fg_rgba[:3]) if fg_rgba and fg_rgba[3] == 255 else None
    ratios = []
    min_lum, max_lum = 1.0, 0.0
    min_ratio = math.inf
    pair_cache: dict[tuple[int, int, int], tuple[float, float]] = {}
    lum_cache2: dict[tuple[int, int, int], float] = {}
    if ink_imgs is not None:
        bg_mv = memoryview(bg_rgb)
        bk_mv = memoryview(black)
        wh_mv = memoryview(white)
        stride = width * 3
        x0b, x1b = x0 * 3, x1 * 3
        for y in range(y0, y1):
            if rounded_box is not None:
                rx0, rx1 = _rounded_row_span(y, x0, x1, dpr, rounded_box)
                if rx1 <= rx0:
                    continue
            else:
                rx0, rx1 = x0, x1
            row_off = y * stride
            r0, r1 = row_off + rx0 * 3, row_off + rx1 * 3
            # Only skip when every channel matches across black, white, and bg;
            # a row where black == white != bg by >1 must still fail with None.
            if bk_mv[r0:r1] == wh_mv[r0:r1] == bg_mv[r0:r1]:
                continue
            for idx in range(r0, r1, 3):
                r, g, b = bg_rgb[idx], bg_rgb[idx + 1], bg_rgb[idx + 2]
                rk, gk, bk = black[idx], black[idx + 1], black[idx + 2]
                rw, gw, bw = white[idx], white[idx + 1], white[idx + 2]
                # A subpixel can have no ink even when its neighbours do. Only
                # channels unchanged by both fills allow one step of repaint error.
                if not ((rk <= r <= rw or rk == rw and abs(rk - r) <= 1)
                        and (gk <= g <= gw or gk == gw and abs(gk - g) <= 1)
                        and (bk <= b <= bw or bk == bw and abs(bk - b) <= 1)):
                    return None
                if rk == rw and gk == gw and bk == bw:
                    continue
                bg = (r, g, b)
                if fg_bytes is None:
                    cached = pair_cache.get(bg)
                    if cached is None:
                        bl = policy.luminance(bg)
                        fl = solid if solid is not None else policy.luminance(_over(fg_rgba, bg))
                        cached = pair_cache[bg] = (bl, policy.luminance_ratio(fl, bl))
                    bl, cr = cached
                else:
                    bl = lum_cache2.get(bg)
                    if bl is None:
                        bl = lum_cache2[bg] = policy.luminance(bg)
                    fkey = (fg_bytes[idx], fg_bytes[idx + 1], fg_bytes[idx + 2])
                    fl = lum_cache2.get(fkey)
                    if fl is None:
                        fl = lum_cache2[fkey] = policy.luminance(fkey)
                    cr = policy.luminance_ratio(fl, bl)
                if bl < min_lum:
                    min_lum = bl
                if bl > max_lum:
                    max_lum = bl
                ratios.append(cr)
                if cr < min_ratio:
                    min_ratio = cr
                    worst_bg = bg
    else:
        for x, y in pts:
            idx = (y * width + x) * 3
            bg = (bg_rgb[idx], bg_rgb[idx + 1], bg_rgb[idx + 2])
            if fg_bytes is None:
                cached = pair_cache.get(bg)
                if cached is None:
                    bl = policy.luminance(bg)
                    fl = solid if solid is not None else policy.luminance(_over(fg_rgba, bg))
                    cached = pair_cache[bg] = (bl, policy.luminance_ratio(fl, bl))
                bl, cr = cached
            else:
                bl = lum_cache2.get(bg)
                if bl is None:
                    bl = lum_cache2[bg] = policy.luminance(bg)
                fkey = (fg_bytes[idx], fg_bytes[idx + 1], fg_bytes[idx + 2])
                fl = lum_cache2.get(fkey)
                if fl is None:
                    fl = lum_cache2[fkey] = policy.luminance(fkey)
                cr = policy.luminance_ratio(fl, bl)
            if bl < min_lum:
                min_lum = bl
            if bl > max_lum:
                max_lum = bl
            ratios.append(cr)
            if cr < min_ratio:
                min_ratio = cr
                worst_bg = bg
    if not ratios:
        return None
    return {
        "min_ratio": min_ratio,
        "median_ratio": median(ratios),
        "worst_bg": f"#{worst_bg[0]:02x}{worst_bg[1]:02x}{worst_bg[2]:02x}",
        "bg_spread": round(max_lum - min_lum, 4),
        "samples_n": len(ratios),
        "mode": "fg_diff_low_delta" if fg_bytes is not None else "bg_sample",
    }


def box_diff_pixels(
    before_img: tuple[int, int, bytes] | bytes,
    after_img: tuple[int, int, bytes] | bytes,
    rect: dict,
    *,
    dpr: float = 1.0,
    margin: int = 6,
    threshold: int = 8,
) -> int:
    """Count pixels inside rect (expanded by margin) that changed beyond threshold between two frames."""
    w1, h1, b1 = decode_png(before_img) if isinstance(before_img, (bytes, bytearray)) else before_img
    w2, h2, b2 = decode_png(after_img) if isinstance(after_img, (bytes, bytearray)) else after_img
    if w1 != w2 or h1 != h2:
        return 0
    coords = _box_coords(w1, h1, rect, dpr, margin=margin)
    if coords is None:
        return 0
    x0, y0, x1, y1 = coords
    changed = 0
    for y in range(y0, y1):
        row = y * w1 * 3
        for x in range(x0, x1):
            idx = row + x * 3
            if (abs(b1[idx] - b2[idx]) > threshold
                    or abs(b1[idx + 1] - b2[idx + 1]) > threshold
                    or abs(b1[idx + 2] - b2[idx + 2]) > threshold):
                changed += 1
    return changed


def focus_indicator_metrics(
    before_img: tuple[int, int, bytes] | bytes,
    after_img: tuple[int, int, bytes] | bytes,
    rect: dict,
    *,
    dpr: float = 1.0,
    margin: int = 6,
    threshold: int = 8,
) -> dict:
    """Measure changed pixel count, >=3:1 pixel count, and max luminance ratio between blurred and focused captures."""
    w1, h1, b1 = decode_png(before_img) if isinstance(before_img, (bytes, bytearray)) else before_img
    w2, h2, b2 = decode_png(after_img) if isinstance(after_img, (bytes, bytearray)) else after_img
    if w1 != w2 or h1 != h2:
        return {"changed_px": 0, "contrast_3_px": 0, "max_ratio": 0.0}
    coords = _box_coords(w1, h1, rect, dpr, margin=margin)
    if coords is None:
        return {"changed_px": 0, "contrast_3_px": 0, "max_ratio": 0.0}
    x0, y0, x1, y1 = coords
    lum_cache: dict[tuple[int, int, int], float] = {}
    changed = 0
    contrast_3 = 0
    max_ratio = 0.0
    stride = w1 * 3
    for y in range(y0, y1):
        row = y * stride
        for x in range(x0, x1):
            idx = row + x * 3
            r1, g1, bb1 = b1[idx], b1[idx + 1], b1[idx + 2]
            r2, g2, bb2 = b2[idx], b2[idx + 1], b2[idx + 2]
            if (abs(r1 - r2) > threshold
                    or abs(g1 - g2) > threshold
                    or abs(bb1 - bb2) > threshold):
                changed += 1
                k1 = (r1, g1, bb1)
                l1 = lum_cache.get(k1)
                if l1 is None:
                    l1 = lum_cache[k1] = policy.luminance(k1)
                k2 = (r2, g2, bb2)
                l2 = lum_cache.get(k2)
                if l2 is None:
                    l2 = lum_cache[k2] = policy.luminance(k2)
                cr = policy.luminance_ratio(l1, l2)
                if cr >= 3.0:
                    contrast_3 += 1
                if cr > max_ratio:
                    max_ratio = cr
    return {"changed_px": changed, "contrast_3_px": contrast_3, "max_ratio": round(max_ratio, 2)}
