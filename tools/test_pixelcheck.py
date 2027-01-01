"""Unit tests for pure-stdlib PNG decoding and pixel-level contrast sampling."""
import struct
import unittest
import zlib

import pixelcheck


def make_png(width: int, height: int, pixels: list[tuple[int, int, int] | tuple[int, int, int, int]], *,
             rgba: bool = False, filt: int | tuple[int, ...] = 0) -> bytes:
    bpp = 4 if rgba else 3
    stride = width * bpp
    raw_rows = bytearray()
    for y in range(height):
        row = bytearray()
        for x in range(width):
            row.extend(pixels[y * width + x])
        prev = bytearray()
        if y > 0:
            for x in range(width):
                prev.extend(pixels[(y - 1) * width + x])
        else:
            prev = bytearray(stride)
        row_filter = filt if isinstance(filt, int) else filt[y]
        raw_rows.append(row_filter)
        for i in range(stride):
            a = row[i - bpp] if i >= bpp else 0
            b = prev[i]
            c = prev[i - bpp] if i >= bpp else 0
            if row_filter == 0:
                val = row[i]
            elif row_filter == 1:
                val = (row[i] - a) & 0xFF
            elif row_filter == 2:
                val = (row[i] - b) & 0xFF
            elif row_filter == 3:
                val = (row[i] - ((a + b) >> 1)) & 0xFF
            elif row_filter == 4:
                val = (row[i] - pixelcheck._paeth(a, b, c)) & 0xFF
            raw_rows.append(val)

    def chunk(kind: bytes, data: bytes) -> bytes:
        crc = zlib.crc32(kind + data) & 0xFFFFFFFF
        return struct.pack(">I", len(data)) + kind + data + struct.pack(">I", crc)

    ihdr = struct.pack(">IIBBBBB", width, height, 8, 6 if rgba else 2, 0, 0, 0)
    return (
        b"\x89PNG\r\n\x1a\n"
        + chunk(b"IHDR", ihdr)
        + chunk(b"IDAT", zlib.compress(bytes(raw_rows)))
        + chunk(b"IEND", b"")
    )


class PixelCheckTests(unittest.TestCase):
    def test_decode_png_handles_all_five_filters_and_rgba(self):
        expected = [
            (10, 20, 30), (100, 120, 140), (250, 10, 0),
            (50, 60, 70), (200, 200, 200), (0, 255, 128),
        ]
        expected_bytes = bytes(c for px in expected for c in px)
        for filt in range(5):
            with self.subTest(filt=filt):
                png = make_png(3, 2, expected, rgba=False, filt=filt)
                w, h, rgb = pixelcheck.decode_png(png)
                self.assertEqual((w, h, rgb), (3, 2, expected_bytes))

        # RGBA pixel at 0 alpha composites over white.
        rgba_png = make_png(2, 1, [(0, 0, 0, 0), (0, 0, 0, 255)], rgba=True, filt=0)
        w, h, rgb = pixelcheck.decode_png(rgba_png)
        self.assertEqual((w, h, rgb), (2, 1, bytes([255, 255, 255, 0, 0, 0])))

    def test_decode_png_up_wraps_each_channel_and_uses_the_last_decoded_row(self):
        pixels = [
            (255, 127, 128), (1, 255, 255),
            (0, 128, 0), (255, 254, 0),
            (255, 0, 255), (0, 0, 128),
            (127, 128, 255), (255, 0, 127),
            (254, 0, 0), (0, 255, 128),
        ]
        expected = bytes(c for pixel in pixels for c in pixel)
        for middle in (0, 1, 3, 4):
            with self.subTest(middle=middle):
                png = make_png(2, 5, pixels, filt=(2, 2, 2, middle, 2))
                self.assertEqual(pixelcheck.decode_png(png), (2, 5, expected))

    def test_decode_png_up_reconstructs_rgba_before_compositing(self):
        pixels = [(255, 127, 128, 255), (0, 128, 255, 0), (1, 0, 127, 255)]
        png = make_png(1, 3, pixels, rgba=True, filt=2)
        self.assertEqual(pixelcheck.decode_png(png), (1, 3, bytes([255, 127, 128, 255, 255, 255, 1, 0, 127])))

    def test_decode_png_sub_filter_matches_reference_across_widths_and_opaque_rgba(self):
        def expected_rgb(pixels, rgba):
            out = bytearray()
            for px in pixels:
                if not rgba or px[3] == 255:
                    out.extend(px[:3])
                else:
                    a = px[3]
                    out.extend(255 if a == 0 else round(255 + (c - 255) * a / 255) for c in px[:3])
            return bytes(out)

        for width in (1, 2, 3, 7, 16, 65):
            for rgba, opaque in ((False, True), (True, True), (True, False)):
                height = 3
                pixels = []
                for y in range(height):
                    for x in range(width):
                        r = (x * 73 + y * 131 + 255) & 0xFF
                        g = (x * 127 + y * 19 + 128) & 0xFF
                        b = (x * 251 + y * 61) & 0xFF
                        if rgba:
                            a = 255 if opaque else ((x * 53 + y * 97) & 0xFF)
                            pixels.append((r, g, b, a))
                        else:
                            pixels.append((r, g, b))
                with self.subTest(width=width, rgba=rgba, opaque=opaque):
                    png = make_png(width, height, pixels, rgba=rgba, filt=1)
                    self.assertEqual(pixelcheck.decode_png(png), (width, height, expected_rgb(pixels, rgba)))

        # Verify Sub -> Up / Average / Paeth handoff preserves `prev` row state accurately.
        width, height = 9, 8
        pixels = [((x * 91 + y * 47) & 0xFF, (x * 37 + y * 199) & 0xFF, (x * 173 + y * 29) & 0xFF, 255)
                  for y in range(height) for x in range(width)]
        png = make_png(width, height, pixels, rgba=True, filt=(1, 2, 1, 0, 2, 3, 4, 1))
        self.assertEqual(pixelcheck.decode_png(png), (width, height, expected_rgb(pixels, True)))

    def test_sample_box_contrast_gradient_reports_worst_and_median(self):
        # Left half black, right half white.
        pixels = []
        for _y in range(10):
            for x in range(10):
                pixels.append((0, 0, 0) if x < 5 else (255, 255, 255))
        bg = make_png(10, 10, pixels)
        # Black text passes on white half (21:1) but fails on black half (1:1).
        res = pixelcheck.sample_box_contrast(bg, "#000000", {"x": 0, "y": 0, "w": 10, "h": 10})
        self.assertIsNotNone(res)
        self.assertEqual(res["min_ratio"], 1.0)
        self.assertEqual(res["worst_bg"], "#000000")
        self.assertGreater(res["bg_spread"], 0.99)
        self.assertEqual(res["mode"], "bg_sample")

    def test_direct_pixel_limits_do_not_round_a_miss_up(self):
        white = (1, 1, b"\xff\xff\xff")
        for color, limit in (("#6c7b67", 4.5), ("#66a453", 3)):
            with self.subTest(color=color):
                run = pixelcheck.sample_box_contrast(white, color, {"x": 0, "y": 0, "w": 1, "h": 1})
                self.assertLess(run["min_ratio"], limit)
                self.assertGreater(run["min_ratio"], limit - .00005)

    def test_ink_exposures_ignore_spaces_but_find_invisible_strokes(self):
        black, white = b"\0\0\0", b"\xff\xff\xff"
        rect = {"x": 0, "y": 0, "w": 3, "h": 1}
        backdrop = (3, 1, black + white + black)
        light = (3, 1, white * 3)
        visible = pixelcheck.sample_box_contrast(backdrop, "#ffffff", rect, ink_imgs=(backdrop, light))
        self.assertEqual((visible["samples_n"], visible["min_ratio"]), (2, 21))
        invisible = pixelcheck.sample_box_contrast(backdrop, "#ffffff", rect, ink_imgs=((3, 1, black * 3), light))
        self.assertEqual((invisible["samples_n"], invisible["min_ratio"]), (3, 1))

    def test_gradient_roundoff_is_only_ignored_outside_the_ink(self):
        rect = {"x": 0, "y": 0, "w": 2, "h": 1}
        dark = (2, 1, b"\0\0\0\x38\x32\x20")
        light = (2, 1, b"\xff\xff\xff\x38\x32\x20")
        backdrop = (2, 1, b"\0\0\0\x37\x32\x20")
        run = pixelcheck.sample_box_contrast(backdrop, "#000000", rect, ink_imgs=(dark, light))
        self.assertEqual((run["samples_n"], run["min_ratio"], run["worst_bg"]), (1, 1, "#000000"))
        moved = (2, 1, b"\0\0\0\x36\x32\x20")
        self.assertIsNone(pixelcheck.sample_box_contrast(moved, "#000000", rect, ink_imgs=(dark, light)))
        changed_stroke = (2, 1, b"\x01\0\0\x38\x32\x20")
        self.assertIsNone(pixelcheck.sample_box_contrast(backdrop, "#000000", rect, ink_imgs=(changed_stroke, light)))

    def test_subpixel_roundoff_only_applies_to_channels_without_ink(self):
        rect = {"x": 0, "y": 0, "w": 1, "h": 1}
        hidden = (1, 1, bytes.fromhex("665561"))

        def sample(black, white):
            masks = (1, 1, bytes.fromhex(black)), (1, 1, bytes.fromhex(white))
            return pixelcheck.sample_box_contrast(hidden, "#665561", rect, ink_imgs=masks)

        # Image-backed button: only blue stayed at 0x60. Use the actual hidden
        # colour for contrast, not the value from either mask.
        for black, white in (("384960", "d7a060"), ("675460", "6754ff")):
            with self.subTest(black=black, white=white):
                run = sample(black, white)
                self.assertEqual((run["samples_n"], run["worst_bg"], run["min_ratio"]), (1, "#665561", 1))
        self.assertIsNone(sample("674960", "d7a060"))  # red below its lower bound by one
        self.assertIsNone(sample("384960", "d75460"))  # green above its upper bound by one
        self.assertIsNone(sample("38495f", "d7a05f"))  # stationary blue off by two
        self.assertIsNone(sample("384962", "d7a060"))  # reversed blue bounds

    def test_missing_ink_or_incompatible_frames_cannot_settle_contrast(self):
        white = (2, 2, b"\xff" * 12)
        black = (2, 2, b"\0" * 12)
        smaller = (2, 1, b"\0" * 6)
        rect = {"x": 0, "y": 0, "w": 2, "h": 2}
        for frames in (dict(fg_img=smaller), dict(ink_imgs=(smaller, white)),
                       dict(ink_imgs=(white, white)), dict(ink_imgs=(white, black))):
            with self.subTest(frames=frames):
                self.assertIsNone(pixelcheck.sample_box_contrast(white, "#000000", rect, **frames))

    def test_sample_box_contrast_fg_diff_measures_rendered_stroke_pixels(self):
        bg_pixels = [(255, 255, 255)] * 100
        fg_pixels = [(255, 255, 255)] * 100
        # Paint a faint grey stroke (#cccccc) inside the middle of the box.
        for i in (44, 45, 54, 55):
            fg_pixels[i] = (204, 204, 204)
        bg = make_png(10, 10, bg_pixels)
        fg = make_png(10, 10, fg_pixels)
        res = pixelcheck.sample_box_contrast(bg, "#000000", {"x": 0, "y": 0, "w": 10, "h": 10}, fg_img=fg)
        self.assertEqual(res["mode"], "fg_diff")
        self.assertLess(res["min_ratio"], 2.0)

    def test_sample_box_contrast_fg_diff_low_delta_does_not_false_pass(self):
        bg_pixels = [(255, 255, 255)] * 100
        fg_pixels = [(248, 248, 248)] * 100  # channel delta = 7 (< 12)
        bg = make_png(10, 10, bg_pixels)
        fg = make_png(10, 10, fg_pixels)
        # Even though fg_hex is black (21:1), actual rendered delta is faint and must not false-pass.
        res = pixelcheck.sample_box_contrast(bg, "#000000", {"x": 0, "y": 0, "w": 10, "h": 10}, fg_img=fg)
        self.assertIsNotNone(res)
        self.assertEqual(res["mode"], "fg_diff_low_delta")
        self.assertLess(res["min_ratio"], 1.2)
        self.assertEqual(res["worst_bg"], "#ffffff")

    def test_sample_box_contrast_fg_diff_worst_bg_matches_min_core(self):
        # Build a 6x6 box (inset to 4x4 = 16 pts by _box_coords).
        bg_pixels = [(255, 255, 255)] * 36
        fg_pixels = [(255, 255, 255)] * 36
        # 4 low-contrast fringe pixels on pure black (#000000) -> dropped as lower half.
        for x, y in ((1, 1), (2, 1), (3, 1), (4, 1)):
            bg_pixels[y * 6 + x] = (0, 0, 0)
            fg_pixels[y * 6 + x] = (20, 20, 20)
        # 2 core pixels on #282828 with white ink -> lowest ratio in the upper core half.
        for x, y in ((1, 2), (2, 2)):
            bg_pixels[y * 6 + x] = (40, 40, 40)
            fg_pixels[y * 6 + x] = (255, 255, 255)
        # 2 core pixels on #000000 with white ink -> highest ratio (21:1).
        for x, y in ((3, 2), (4, 2)):
            bg_pixels[y * 6 + x] = (0, 0, 0)
            fg_pixels[y * 6 + x] = (255, 255, 255)
        bg = make_png(6, 6, bg_pixels)
        fg = make_png(6, 6, fg_pixels)
        res = pixelcheck.sample_box_contrast(bg, "#000000", {"x": 0, "y": 0, "w": 6, "h": 6}, fg_img=fg)
        self.assertEqual(res["mode"], "fg_diff")
        self.assertEqual(res["samples_n"], 4)
        self.assertEqual(res["worst_bg"], "#282828")
        self.assertGreater(res["min_ratio"], 7.0)
        self.assertLess(res["min_ratio"], 15.0)

    def test_box_diff_pixels_counts_changed_focus_ring(self):
        before = make_png(20, 20, [(255, 255, 255)] * 400)
        after_pixels = [(255, 255, 255)] * 400
        # Draw a focus ring 2 px outside rect (x=5..15, y=5..15).
        for x in range(4, 16):
            after_pixels[3 * 20 + x] = (0, 90, 200)
        after = make_png(20, 20, after_pixels)
        self.assertEqual(pixelcheck.box_diff_pixels(before, before, {"x": 5, "y": 5, "w": 10, "h": 10}), 0)
        self.assertEqual(pixelcheck.box_diff_pixels(before, after, {"x": 5, "y": 5, "w": 10, "h": 10}), 12)

    def test_sample_box_contrast_row_skip_preserves_repaint_error_and_repeated_bg(self):
        # 1. Row where black == white != bg by >1 must NOT be skipped; it must return None.
        bg_ok = make_png(4, 3, [(240, 240, 240)] * 12)
        bg_drift = make_png(4, 3, [(240, 240, 240)] * 8 + [(238, 240, 240)] + [(240, 240, 240)] * 3)
        dark = [(240, 240, 240)] * 12
        light = [(240, 240, 240)] * 12
        # Single ink pixel in row 1
        dark[1 * 4 + 2] = (0, 0, 0)
        light[1 * 4 + 2] = (255, 255, 255)
        masks = (pixelcheck.decode_png(make_png(4, 3, dark)), pixelcheck.decode_png(make_png(4, 3, light)))
        rect = {"x": 0, "y": 0, "w": 4, "h": 3}
        res_ok = pixelcheck.sample_box_contrast(bg_ok, "#111111", rect, ink_imgs=masks)
        self.assertIsNotNone(res_ok)
        self.assertEqual(res_ok["samples_n"], 1)
        self.assertEqual(res_ok["worst_bg"], "#f0f0f0")
        self.assertIsNone(pixelcheck.sample_box_contrast(bg_drift, "#111111", rect, ink_imgs=masks))

        # 2. Repeated background colors with translucent fg and untouched fg_img rows.
        bg_rep = [(250, 250, 250)] * 16 + [(200, 210, 220)] * 16
        dark_rep = list(bg_rep)
        light_rep = list(bg_rep)
        for x in range(8):
            dark_rep[2 * 8 + x] = (0, 0, 0)
            light_rep[2 * 8 + x] = (255, 255, 255)
        res_semi = pixelcheck.sample_box_contrast(
            pixelcheck.decode_png(make_png(8, 4, bg_rep)),
            "#00000080",
            {"x": 0, "y": 0, "w": 8, "h": 4},
            ink_imgs=(pixelcheck.decode_png(make_png(8, 4, dark_rep)), pixelcheck.decode_png(make_png(8, 4, light_rep))),
        )
        self.assertEqual(res_semi["samples_n"], 8)
        self.assertEqual(res_semi["worst_bg"], "#c8d2dc")

        # 3. fg_img with untouched top/bottom rows still finds core stroke pixels accurately.
        fg_rep = list(bg_rep)
        for x in range(4):
            fg_rep[2 * 8 + x] = (20, 20, 20)
        res_fg = pixelcheck.sample_box_contrast(
            pixelcheck.decode_png(make_png(8, 4, bg_rep)),
            "#000000",
            {"x": 0, "y": 0, "w": 8, "h": 4},
            fg_img=pixelcheck.decode_png(make_png(8, 4, fg_rep)),
            ink_imgs=(pixelcheck.decode_png(make_png(8, 4, dark_rep)), pixelcheck.decode_png(make_png(8, 4, light_rep))),
        )
        self.assertEqual(res_fg["mode"], "fg_diff")
        self.assertEqual(res_fg["samples_n"], 2)

    def test_decode_png_large_filter_3_and_4_rgb_and_rgba_exact(self):
        # Verify fast-path Average (filter 3) and Paeth (filter 4) match reference across
        # odd widths, multiple rows (y==0 and y>0), RGB, and opaque/translucent RGBA.
        for width, height in ((1, 1), (3, 4), (17, 6), (64, 5)):
            for rgba in (False, True):
                pixels = [
                    (
                        (x * 73 + y * 131 + 19) & 0xFF,
                        (x * 127 + y * 29 + 91) & 0xFF,
                        (x * 251 + y * 61 + 7) & 0xFF,
                        255 if (y % 2 == 0) else ((x * 53 + y * 97) & 0xFF),
                    )
                    if rgba
                    else (
                        (x * 73 + y * 131 + 19) & 0xFF,
                        (x * 127 + y * 29 + 91) & 0xFF,
                        (x * 251 + y * 61 + 7) & 0xFF,
                    )
                    for y in range(height)
                    for x in range(width)
                ]
                expected = bytearray()
                for px in pixels:
                    if not rgba or px[3] == 255:
                        expected.extend(px[:3])
                    else:
                        a = px[3]
                        expected.extend(255 if a == 0 else round(255 + (c - 255) * a / 255) for c in px[:3])
                for flt in (3, 4):
                    with self.subTest(w=width, h=height, rgba=rgba, flt=flt):
                        png = make_png(width, height, pixels, rgba=rgba, filt=flt)
                        self.assertEqual(pixelcheck.decode_png(png), (width, height, bytes(expected)))

    def test_focus_indicator_metrics_distinguishes_none_weak_and_strong_rings(self):
        base = [(255, 255, 255)] * (20 * 20)
        weak = list(base)
        strong = list(base)
        for x in range(2, 18):
            weak[2 * 20 + x] = (230, 230, 230)    # ~1.25:1 against white (delta=25 > 8)
            weak[17 * 20 + x] = (230, 230, 230)
            strong[2 * 20 + x] = (0, 60, 180)     # >7:1 against white
            strong[17 * 20 + x] = (0, 60, 180)
        base_img = pixelcheck.decode_png(make_png(20, 20, base))
        weak_img = pixelcheck.decode_png(make_png(20, 20, weak))
        strong_img = pixelcheck.decode_png(make_png(20, 20, strong))
        rect = {"x": 0, "y": 0, "w": 20, "h": 20}
        self.assertEqual(
            pixelcheck.focus_indicator_metrics(base_img, base_img, rect, margin=0),
            {"changed_px": 0, "contrast_3_px": 0, "max_ratio": 0.0},
        )
        m_weak = pixelcheck.focus_indicator_metrics(base_img, weak_img, rect, margin=0)
        self.assertGreater(m_weak["changed_px"], 0)
        self.assertEqual(m_weak["contrast_3_px"], 0)
        self.assertLess(m_weak["max_ratio"], 3.0)
        m_strong = pixelcheck.focus_indicator_metrics(base_img, strong_img, rect, margin=0)
        self.assertEqual(m_strong["contrast_3_px"], 32)
        self.assertGreater(m_strong["max_ratio"], 7.0)

    def test_sample_box_contrast_fg_diff_filters_antialiased_fringe_ramps(self):
        def render(core_rgb, fringe_outer, fringe_inner):
            w, h = 20, 12
            bg = [(255, 255, 255)] * (w * h)
            fg = list(bg)
            for y in range(2, 10):
                fg[y * w + 7] = fringe_outer
                fg[y * w + 8] = fringe_inner
                fg[y * w + 9] = core_rgb
                fg[y * w + 10] = core_rgb
                fg[y * w + 11] = fringe_inner
                fg[y * w + 12] = fringe_outer
            return (
                pixelcheck.decode_png(make_png(w, h, bg)),
                pixelcheck.decode_png(make_png(w, h, fg)),
            )

        rect = {"x": 0, "y": 0, "w": 20, "h": 12}
        bg_ok, fg_ok = render((122, 122, 122), (215, 215, 215), (180, 180, 180))
        res_ok = pixelcheck.sample_box_contrast(bg_ok, "#7a7a7a", rect, fg_img=fg_ok)
        self.assertIsNotNone(res_ok)
        self.assertEqual(res_ok["mode"], "fg_diff")
        self.assertGreater(res_ok["min_ratio"], 3.5)

        bg_bad, fg_bad = render((187, 187, 187), (230, 230, 230), (210, 210, 210))
        res_bad = pixelcheck.sample_box_contrast(bg_bad, "#bbbbbb", rect, fg_img=fg_bad)
        self.assertIsNotNone(res_bad)
        self.assertEqual(res_bad["mode"], "fg_diff")
        self.assertLess(res_bad["min_ratio"], 2.2)

    def test_sample_box_contrast_rounded_box_excludes_outer_corners_only(self):
        w, h = 40, 24
        bg = [(255, 255, 255)] * (w * h)
        dark = list(bg)
        light = list(bg)
        # Put a real ink pixel strictly inside the rounded field center.
        dark[12 * w + 20] = (0, 0, 0)
        light[12 * w + 20] = (255, 255, 255)
        # Shift an outer corner pixel outside the r=12 curve between bg and masks.
        bg[0 * w + 0] = (200, 200, 200)
        dark[0 * w + 0] = (220, 220, 220)
        light[0 * w + 0] = (220, 220, 220)

        rect = {"x": 0, "y": 0, "w": w, "h": h}
        rbox = {"x": 0, "y": 0, "w": w, "h": h, "radii": [[12, 12], [12, 12], [12, 12], [12, 12]], "borders": [1, 1, 1, 1]}
        masks = (
            pixelcheck.decode_png(make_png(w, h, dark)),
            pixelcheck.decode_png(make_png(w, h, light)),
        )
        # Without rounded_box, the outer corner repaint drift returns None.
        self.assertIsNone(pixelcheck.sample_box_contrast(make_png(w, h, bg), "#111111", rect, ink_imgs=masks))
        # With rounded_box, the outer corner is excluded and the interior ink pixel is measured.
        res = pixelcheck.sample_box_contrast(make_png(w, h, bg), "#111111", rect, ink_imgs=masks, rounded_box=rbox)
        self.assertIsNotNone(res)
        self.assertEqual(res["samples_n"], 1)
        self.assertEqual(res["worst_bg"], "#ffffff")

        # Drifting a pixel strictly INSIDE the rounded padding curve must still return None.
        bg_inner = list(bg)
        bg_inner[12 * w + 19] = (250, 250, 250)
        self.assertIsNone(pixelcheck.sample_box_contrast(make_png(w, h, bg_inner), "#111111", rect, ink_imgs=masks, rounded_box=rbox))


if __name__ == "__main__":
    unittest.main()
