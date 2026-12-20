#!/usr/bin/env python3
"""Glass tori drifting over rows of text in a photographed studio, for the terminal (truecolor half blocks, no dependencies).

Run:       python3 torusdrift.py [--count 1-8] [--motion roam|fixed] [--text "hello world!"]
Snapshot:  python3 torusdrift.py --at 12 [same options]   (one plain-text frame)
Checks:    python3 torusdrift.py --selftest | --dump 600

The page logic (PAGE section below) is a line-for-line port of the three.js page
(ThreeJS/ThreeJSTorusDrift/index.html): layout(), roam(), addRing(), setCount(), layoutBackdrop(), paintRow()
and the animation loop. checks/js-twin.mjs runs the page's own functions and compares them with --dump.
"""
import argparse
import json
import math
import os
import re
import select
import shutil
import signal
import sys
import time

try:
    import termios
    import tty
except ImportError:  # non-POSIX: run without keyboard or mouse controls
    termios = tty = None

M32 = 0xFFFFFFFF
SEED = 20261220


def imul(a, b):
    """Math.imul on uint32 inputs, returned as uint32 (the same low 32 bits)."""
    return (a * b) & M32


def mulberry32(seed):
    a = seed & M32

    def rng():
        nonlocal a
        a = (a + 0x6D2B79F5) & M32
        t = a
        t = imul(t ^ (t >> 15), t | 1)
        t = (t ^ (t + imul(t ^ (t >> 7), t | 61))) & M32
        return ((t ^ (t >> 14)) & M32) / 4294967296
    return rng


# ================================ PAGE (port of index.html) ================================
# Numbers are read off the page; the line numbers are index.html's.

DEG2RAD = math.pi / 180                      # THREE.MathUtils.DEG2RAD
CAM_Z, TEXT_Z = 5, -1.6                      # l.159
FOV = 40                                     # l.160  PerspectiveCamera(40, 1, 0.1, 50)
VIEW_YAW = 190.8 * DEG2RAD                   # l.170
LAMP = (0.4342, 0.6874, -0.5822)             # l.171  the HDR's brightest 0.05%, photo frame
ROW_PX = 256                                 # l.213
TONE_OUTLINE = ("#8f98c2", "#5d6488")        # l.282  even rows, odd rows
TEXT_DEFAULT, TEXT_MAX = "hello world!", 40  # l.109  value, maxlength
TORUS_R, TORUS_TUBE = 1, 0.4                 # l.307  TorusGeometry(1, 0.4, 128, 256)
OUTER = 2 * (1 + 0.4)                        # l.308
# MeshPhysicalMaterial, l.291-305
GLASS = {"thickness": 1.2, "roughness": 0.0, "ior": 1.25, "dispersion": 4.0}
CLEARCOAT, CLEARCOAT_ROUGHNESS, ENV_INTENSITY, SPECULAR_INTENSITY = 1, 0, 1.6, 1
# The panel's range inputs, l.118-122: (min, max, step, digits shown)
SLIDERS = {"thickness": (0, 3, 0.05, 2), "roughness": (0, 1, 0.05, 2), "ior": (1, 2.333, 0.01, 2), "dispersion": (0, 10, 0.1, 1)}
COUNT_MIN, COUNT_MAX = 1, 8                  # l.118
# Lights, l.197-205: colour (sRGB hex), intensity, position
KEY_LIGHT = (0xffffff, 2)
GLINT_L = (0xdfefff, 3, (-4, -1.5, 2))
GLINT_R = (0xfff1e0, 2, (4, 1, 1.5))


def js_round(x):
    """Math.round: halves go up."""
    return math.floor(x + 0.5)


def js_sign(x):
    return 1 if x > 0 else (-1 if x < 0 else 0)


def lerp(x, y, t):
    """THREE.MathUtils.lerp."""
    return (1 - t) * x + t * y


def v2_normalize(v):
    """THREE.Vector2.normalize: divideScalar(length || 1), which multiplies by 1 / length."""
    ln = math.sqrt(v[0] * v[0] + v[1] * v[1]) or 1
    s = 1 / ln
    v[0] *= s
    v[1] *= s


def v2_rotate_around_origin(v, angle):
    """THREE.Vector2.rotateAround(ORIGIN, angle)."""
    c, s = math.cos(angle), math.sin(angle)
    x, y = v[0] - 0, v[1] - 0
    v[0] = x * c - y * s + 0
    v[1] = x * s + y * c + 0


class Ring:
    __slots__ = ("pos", "rot", "scale", "heading", "wander", "pace", "spin", "yaw")


class TextRow:
    __slots__ = ("solid", "tone", "dir", "y", "has_map", "offset", "repeat", "rate", "c_width")

    def __init__(self):
        self.has_map, self.offset, self.repeat, self.rate, self.c_width = False, 0.0, 1.0, 0, 64


class Page:
    """The page's module state and its functions, in the page's order of calls (and of Math.random calls)."""

    def __init__(self, rng, aspect, count=1, motion="roam", text=TEXT_DEFAULT, still=False, measure=None):
        self.rng = rng
        self.measure = measure or measure_text
        self.aspect = 1
        self.text = text[:TEXT_MAX]
        self.text_rows = []
        self.row_h, self.rows_w = 1, 1
        self.rings = []
        self.bounds = [0.0, 0.0]
        self.speed = 1
        self.front = {"w": 1, "h": 1}
        self.sizes = {"fixed": 1, "roam": 1}
        self.fixed_spots = []
        self.tilt, self.tilt_target = [0.0, 0.0], [0.0, 0.0]
        self.still = still
        self.glass = dict(GLASS)
        self.resize(aspect)                                     # l.374
        self.motion = "roam"
        self.set_motion("fixed" if motion == "fixed" else "roam")   # l.433-440
        self.set_count(min(COUNT_MAX, max(COUNT_MIN, count)))   # l.445-454

    # l.221 paintRow
    def paint_row(self, row):
        s = (self.text.strip() or " ") + "   \u00b7   "
        c_width = min(4096, max(64, math.ceil(self.measure(s))))
        tile_w = (c_width / ROW_PX) * self.row_h
        row.repeat = self.rows_w / tile_w
        row.offset = row.offset if row.has_map else self.rng()
        row.has_map = True
        row.c_width = c_width
        row.rate = (self.rows_w * 0.035) / tile_w * row.dir

    def paint_rows(self):
        for r in self.text_rows:
            self.paint_row(r)

    def set_text(self, text):                                  # l.251 the input event
        self.text = text[:TEXT_MAX]
        self.paint_rows()

    # l.254 layoutBackdrop
    def layout_backdrop(self):
        vw, vh = self.view_size(CAM_Z - TEXT_Z)
        n = max(3, js_round(vh / min(vw * 0.12, vh * 0.2)))
        if n % 2 == 0:
            n += 1
        self.row_h = vh / n
        self.rows_w = vw * 1.02
        while len(self.text_rows) < n:
            self.text_rows.append(TextRow())
        while len(self.text_rows) > n:
            self.text_rows.pop()
        for i, r in enumerate(self.text_rows):
            r.solid = i == (n - 1) / 2
            r.tone = TONE_OUTLINE[1] if i % 2 else TONE_OUTLINE[0]
            r.dir = 1 if i % 2 else -1
            r.y = ((n - 1) / 2 - i) * self.row_h
        self.paint_rows()

    # l.340 viewSize
    def view_size(self, dist):
        h = 2 * math.tan((FOV / 2) * DEG2RAD) * dist
        return h * self.aspect, h

    # l.344 resize (window.innerWidth / innerHeight -> the picture's pixel aspect)
    def resize(self, aspect):
        self.aspect = aspect
        self.layout_backdrop()
        w, h = self.view_size(CAM_Z)
        self.front = {"w": w, "h": h}
        self.speed = max(w, h) * 0.16
        self.layout()

    # l.357 layout
    def layout(self):
        fw, fh = self.front["w"], self.front["h"]
        n = max(1, len(self.rings))
        cols = min(n, max(1, js_round(math.sqrt(n * fw / fh))))
        rows = math.ceil(n / cols)
        cell_w, cell_h = fw * 0.9 / cols, fh * 0.8 / rows
        self.sizes["fixed"] = min(min(fw * 0.42, fh * 0.72), min(cell_w, cell_h) * 0.9) / OUTER
        self.fixed_spots = []
        for i in range(n):
            r, c = i // cols, i % cols
            in_row = n - r * cols if r == rows - 1 else cols
            self.fixed_spots.append([(c - (in_row - 1) / 2) * cell_w, ((rows - 1) / 2 - r) * cell_h, 0])
        s = self.sizes["roam"] = min(fw * 0.3, fh * 0.5) / OUTER / math.pow(n, 0.4)
        self.bounds = [max(0, fw / 2 - 1.4 * s), max(0, fh / 2 - 1.4 * s)]

    # l.388 roam
    def roam(self, ring, dt):
        p, h = ring.pos, ring.heading
        ring.wander += dt
        v2_rotate_around_origin(h, math.sin(ring.wander * 0.4) * 0.35 * dt)
        v2_normalize(h)
        p[0] += h[0] * self.speed * ring.pace * dt
        p[1] += h[1] * self.speed * ring.pace * dt
        if abs(p[0]) > self.bounds[0]:
            side = js_sign(p[0])
            p[0] = side * self.bounds[0]
            h[0] = -side * abs(h[0])
        if abs(p[1]) > self.bounds[1]:
            side = js_sign(p[1])
            p[1] = side * self.bounds[1]
            h[1] = -side * abs(h[1])

    # l.406 addRing
    def add_ring(self):
        rng = self.rng
        first = len(self.rings) == 0
        angle = 0.7 if first else rng() * math.pi * 2
        ring = Ring()
        ring.pos = [0.0, 0.0, 0.0]
        ring.rot = [0.0, 0.0, 0.0]
        if not first:
            x = (rng() * 2 - 1) * self.bounds[0]
            y = (rng() * 2 - 1) * self.bounds[1]
            ring.pos = [x, y, 0]
        ring.rot[0] = 0 if first else rng() * math.pi * 2
        ring.scale = self.sizes[self.motion] if first else 0.001
        ring.heading = [math.cos(angle), math.sin(angle)]
        ring.wander = rng() * 10
        ring.pace = 1 if first else 0.8 + rng() * 0.4
        ring.spin = 1.2 if first else 0.9 + rng() * 0.6
        ring.yaw = 0 if first else rng() * math.pi
        self.rings.append(ring)

    # l.423 setCount
    def set_count(self, n):
        while len(self.rings) < n:
            self.add_ring()
        while len(self.rings) > n:
            self.rings.pop()
        self.layout()

    # l.434 setMotion
    def set_motion(self, m):
        self.motion = m

    # l.457 the animation loop body, minus renderer.render
    def step(self, delta):
        dt = min(delta, 0.05)
        still = self.still
        roaming = self.motion == "roam" and not still
        ease = 1 if still else 1 - math.exp(-dt * 3)
        size = self.sizes["roam" if roaming else "fixed"]
        a = 1 if still else 1 - math.exp(-dt * 5)
        self.tilt[0] += (self.tilt_target[0] - self.tilt[0]) * a
        self.tilt[1] += (self.tilt_target[1] - self.tilt[1]) * a
        if not still:
            for r in self.text_rows:
                if r.has_map:
                    r.offset = math.fmod(r.offset + r.rate * dt, 1)
        for i, ring in enumerate(self.rings):
            if not still:
                ring.rot[0] += dt * ring.spin
            if roaming:
                self.roam(ring, dt)
            else:
                p, q = ring.pos, self.fixed_spots[i]
                p[0] += (q[0] - p[0]) * ease
                p[1] += (q[1] - p[1]) * ease
                p[2] += (q[2] - p[2]) * ease
            ring.scale = lerp(ring.scale, size, ease)
            ring.rot[1] = ring.yaw + self.tilt[0] * 0.8
            ring.rot[2] = -self.tilt[1] * 0.3


def euler_xyz(x, y, z):
    """Rows of THREE.Matrix4.makeRotationFromEuler for order 'XYZ' (the page's Object3D rotation)."""
    a, b = math.cos(x), math.sin(x)
    c, d = math.cos(y), math.sin(y)
    e, f = math.cos(z), math.sin(z)
    ae, af, be, bf = a * e, a * f, b * e, b * f
    return ((c * e, -c * f, d),
            (af + be * d, ae - bf * d, -b * c),
            (bf - ae * d, be + af * d, a * c))


def photo_uv(dx, dy, dz):
    """Where a world direction lands in the studio photo: three.js r170 turns the lookup by R(-VIEW_YAW)
    (scene.backgroundRotation / environmentRotation, signs flipped as WebGLBackground and WebGLMaterials do),
    then equirectUv(): u = atan(z, x) / 2pi + 0.5, v = asin(y) / pi + 0.5 (v = 1 is the top of the photo)."""
    c, s = math.cos(-VIEW_YAW), math.sin(-VIEW_YAW)
    x = c * dx + s * dz
    z = -s * dx + c * dz
    return math.atan2(z, x) * (1 / (2 * math.pi)) + 0.5, math.asin(max(-1.0, min(1.0, dy))) * (1 / math.pi) + 0.5


def key_light_dir():
    """key.position = LAMP turned about +y by VIEW_YAW (applyAxisAngle), times 10; it shines from there at the origin."""
    c, s = math.cos(VIEW_YAW), math.sin(VIEW_YAW)
    x, y, z = LAMP
    x, z = c * x + s * z, -s * x + c * z
    n = 1 / math.sqrt(x * x + y * y + z * z)
    return x * n, y * n, z * n


# ================================ FONT ================================
# The page paints its text in Bricolage Grotesque 800 on a canvas. A terminal twin has no font engine, so this is a
# 5-wide bitmap face, cap height 7 rows, x-height 5, descenders 2, drawn at the page's size (cap height ~0.7 of the
# 0.62 * ROW_PX font size) and emboldened by half a unit so strokes come out near the 800 weight.
CAP_EM = 0.7          # assumed cap height / font size for the page's face (its metrics are not in the page)
MID_DROP = 0.3        # canvas textBaseline 'middle' sits ~0.3 em above the baseline (also assumed)
FONT_SRC = r"""
A .###.|#...#|#...#|#####|#...#|#...#|#...#
B ####.|#...#|#...#|####.|#...#|#...#|####.
C .###.|#...#|#....|#....|#....|#...#|.###.
D ####.|#...#|#...#|#...#|#...#|#...#|####.
E #####|#....|#....|####.|#....|#....|#####
F #####|#....|#....|####.|#....|#....|#....
G .###.|#...#|#....|#.###|#...#|#...#|.####
H #...#|#...#|#...#|#####|#...#|#...#|#...#
I ###|.#.|.#.|.#.|.#.|.#.|###
J ..###|...#.|...#.|...#.|...#.|#..#.|.##..
K #...#|#..#.|#.#..|##...|#.#..|#..#.|#...#
L #....|#....|#....|#....|#....|#....|#####
M #...#|##.##|#.#.#|#.#.#|#...#|#...#|#...#
N #...#|#...#|##..#|#.#.#|#..##|#...#|#...#
O .###.|#...#|#...#|#...#|#...#|#...#|.###.
P ####.|#...#|#...#|####.|#....|#....|#....
Q .###.|#...#|#...#|#...#|#.#.#|#..#.|.##.#
R ####.|#...#|#...#|####.|#.#..|#..#.|#...#
S .####|#....|#....|.###.|....#|....#|####.
T #####|..#..|..#..|..#..|..#..|..#..|..#..
U #...#|#...#|#...#|#...#|#...#|#...#|.###.
V #...#|#...#|#...#|#...#|#...#|.#.#.|..#..
W #...#|#...#|#...#|#.#.#|#.#.#|#.#.#|.#.#.
X #...#|#...#|.#.#.|..#..|.#.#.|#...#|#...#
Y #...#|#...#|.#.#.|..#..|..#..|..#..|..#..
Z #####|....#|...#.|..#..|.#...|#....|#####
a .....|.....|.###.|....#|.####|#...#|.####
b #....|#....|####.|#...#|#...#|#...#|####.
c .....|.....|.###.|#....|#....|#....|.###.
d ....#|....#|.####|#...#|#...#|#...#|.####
e .....|.....|.###.|#...#|#####|#....|.###.
f ..##|.#..|###.|.#..|.#..|.#..|.#..
g .....|.....|.####|#...#|#...#|#...#|.####|....#|.###.
h #....|#....|####.|#...#|#...#|#...#|#...#
i #|.|#|#|#|#|#
j ..#|...|.##|..#|..#|..#|..#|..#|##.
k #...|#...|#..#|#.#.|##..|#.#.|#..#
l #|#|#|#|#|#|#
m .....|.....|##.#.|#.#.#|#.#.#|#.#.#|#.#.#
n .....|.....|####.|#...#|#...#|#...#|#...#
o .....|.....|.###.|#...#|#...#|#...#|.###.
p .....|.....|####.|#...#|#...#|#...#|####.|#....|#....
q .....|.....|.####|#...#|#...#|#...#|.####|....#|....#
r .....|.....|#.##.|##..#|#....|#....|#....
s .....|.....|.####|#....|.###.|....#|####.
t .#..|.#..|###.|.#..|.#..|.#..|..##
u .....|.....|#...#|#...#|#...#|#...#|.####
v .....|.....|#...#|#...#|#...#|.#.#.|..#..
w .....|.....|#...#|#...#|#.#.#|#.#.#|.#.#.
x .....|.....|#...#|.#.#.|..#..|.#.#.|#...#
y .....|.....|#...#|#...#|#...#|#...#|.####|....#|.###.
z .....|.....|#####|...#.|..#..|.#...|#####
0 .###.|#...#|#..##|#.#.#|##..#|#...#|.###.
1 .#.|##.|.#.|.#.|.#.|.#.|###
2 .###.|#...#|....#|...#.|..#..|.#...|#####
3 #####|...#.|..#..|...#.|....#|#...#|.###.
4 ...#.|..##.|.#.#.|#..#.|#####|...#.|...#.
5 #####|#....|####.|....#|....#|#...#|.###.
6 ..##.|.#...|#....|####.|#...#|#...#|.###.
7 #####|....#|...#.|..#..|.#...|.#...|.#...
8 .###.|#...#|#...#|.###.|#...#|#...#|.###.
9 .###.|#...#|#...#|.####|....#|...#.|.##..
! #|#|#|#|#|.|#
" #.#|#.#
# .#.#.|.#.#.|#####|.#.#.|#####|.#.#.|.#.#.
$ ..#..|.####|#.#..|.###.|..#.#|####.|..#..
% ##...|##..#|...#.|..#..|.#...|#..##|...##
& .##..|#..#.|#.#..|.#...|#.#.#|#..#.|.##.#
' #|#
( ..#|.#.|#..|#..|#..|.#.|..#
) #..|.#.|..#|..#|..#|.#.|#..
* .....|..#..|#.#.#|.###.|#.#.#|..#..
+ .....|..#..|..#..|#####|..#..|..#..
, ..|..|..|..|..|.#|.#|#.
- ....|....|....|####
. .|.|.|.|.|.|#
/ ....#|....#|...#.|..#..|.#...|#....|#....
: .|.|#|.|.|#
; ..|..|.#|..|..|.#|.#|#.
< ...#|..#.|.#..|#...|.#..|..#.|...#
= .....|.....|#####|.....|#####
> #...|.#..|..#.|...#|..#.|.#..|#...
? .###.|#...#|....#|...#.|..#..|.....|..#..
@ .###.|#...#|#.###|#.#.#|#.###|#....|.###.
[ ###|#..|#..|#..|#..|#..|###
\ #....|#....|.#...|..#..|...#.|....#|....#
] ###|..#|..#|..#|..#|..#|###
^ ..#..|.#.#.|#...#
_ .....|.....|.....|.....|.....|.....|.....|#####
` #.|.#
{ ..#|.#.|.#.|#..|.#.|.#.|..#
| #|#|#|#|#|#|#|#|#
} #..|.#.|.#.|..#|.#.|.#.|#..
~ .....|.....|.#...|#.#.#|...#.
\u00b7 ..|..|..|##|##
"""
SPACE_UNITS = 3


def _build_font():
    font = {}
    for line in FONT_SRC.strip("\n").split("\n"):
        ch, rows = line[0], line[2:].split("|")
        if line.startswith("\\u00b7"):
            ch, rows = "\u00b7", line[7:].split("|")
        rows = rows + ["." * len(rows[0])] * (9 - len(rows))
        font[ch] = [r.replace(".", " ") for r in rows]
    return font


FONT = _build_font()


def glyph(ch):
    return FONT.get(ch) or FONT["?"]


def text_units(s):
    """Advance of s in font units (a unit is a seventh of the cap height)."""
    w = 0
    for ch in s:
        w += SPACE_UNITS if ch == " " else len(glyph(ch)[0]) + 1
    return w


def measure_text(s):
    """g.measureText(s).width at the page's 800 0.62 * ROW_PX px font, in canvas pixels (measured on this face)."""
    return text_units(s) * (CAP_EM * ROW_PX * 0.62 / 7)


# ================================ STUDIO (the page's textures, baked) ================================
# The page shows textures/studio_small_09_4k.jpg as the background and lights the glass with
# textures/studio_small_09_1k.hdr.b64.txt (Poly Haven "Studio Small 09", CC0). Python's standard library has no JPEG
# decoder, so `--bake HDR_B64 PHOTO_BMP` turns both into the STUDIO_DATA block at the end of this file:
#   * the photo band the camera can see (photo u 0.53..1.03 around column 0.78, latitude +-21 deg) as sRGB bytes,
#     512 x 120 (1024 per 360 deg); PHOTO_BMP is the 4k JPG made 1024 x 512 by macOS:
#     sips -s format bmp -z 512 1024 textures/studio_small_09_4k.jpg --out photo.bmp
#   * the HDR as RGBE: 192 x 96 for sharp reflections, and the PMREM blur levels mip 4 .. -2 that three.js r170
#     samples for rough ones, each a spherical Gaussian of the sigma PMREMGenerator gives that mip.
BAND_W, BAND_H = 512, 120
BAND_U0, BAND_US = 0.78 - 0.25, 0.5              # photo u of the band's left edge, and its width in u
BAND_V0, BAND_VS = 0.5 + 21 / 180, 42 / 180      # photo v of the band's top edge, and its height in v
ENV_W, ENV_H = 192, 96
# PMREMGenerator (r170, 1024-wide HDR -> cube 256, lodMax 8): sigma per mip is 1 / 2^mip down to mip 4, then
# EXTRA_LOD_SIGMA [0.125, 0.215, 0.35, 0.446, 0.526, 0.582] for mips 3 .. -2. Mips 5 .. 8 all use the 192 x 96 level.
ENV_LEVELS = [(4, 0.0625, 96, 48), (3, 0.125, 48, 24), (2, 0.215, 24, 12), (1, 0.35, 24, 12), (0, 0.446, 24, 12),
              (-1, 0.526, 24, 12), (-2, 0.582, 24, 12)]


def srgb_to_linear(c):
    return c / 12.92 if c <= 0.04045 else ((c + 0.055) / 1.055) ** 2.4


def hex_linear(h):
    """THREE.Color(hex): sRGB hex to linear (r170 colour management)."""
    return tuple(srgb_to_linear(((h >> s) & 255) / 255) for s in (16, 8, 0))


def rgbe_pixels(raw):
    """Decode a Radiance .hdr (new-style RLE or flat) into (width, height, list of linear (r, g, b), top row first)."""
    i = 0
    dims = None
    while dims is None:
        j = raw.index(b"\n", i)
        line, i = raw[i:j], j + 1
        if line.startswith(b"-Y "):
            parts = line.split()
            dims = int(parts[3]), int(parts[1])
    W, H = dims
    out = []
    p = i
    for _ in range(H):
        if raw[p] == 2 and raw[p + 1] == 2 and (raw[p + 2] << 8 | raw[p + 3]) == W:
            p += 4
            chans = []
            for _c in range(4):
                row = bytearray()
                while len(row) < W:
                    n = raw[p]
                    p += 1
                    if n > 128:
                        row += bytes([raw[p]]) * (n - 128)
                        p += 1
                    else:
                        row += raw[p:p + n]
                        p += n
                chans.append(row)
            quads = zip(*chans)
        else:
            quads = [tuple(raw[p + 4 * k:p + 4 * k + 4]) for k in range(W)]
            p += 4 * W
        for r, g, b, e in quads:
            if e == 0:
                out.append((0.0, 0.0, 0.0))
            else:
                f = math.ldexp(1.0, e - 136)
                out.append(((r + 0.5) * f, (g + 0.5) * f, (b + 0.5) * f))
    return W, H, out


def rgbe_encode(rgb):
    """Linear (r, g, b) list to planar RGBE bytes (all r, all g, all b, all e)."""
    planes = [bytearray(), bytearray(), bytearray(), bytearray()]
    for r, g, b in rgb:
        m = max(r, g, b)
        if m < 1e-32:
            q = (0, 0, 0, 0)
        else:
            mant, e = math.frexp(m)
            s = mant * 256 / m
            q = (min(255, int(r * s)), min(255, int(g * s)), min(255, int(b * s)), e + 128)
        for k in range(4):
            planes[k].append(q[k])
    return bytes(planes[0] + planes[1] + planes[2] + planes[3])


def rgbe_decode(data, n):
    """Planar RGBE bytes back to three float lists."""
    rs, gs, bs, es = data[:n], data[n:2 * n], data[2 * n:3 * n], data[3 * n:4 * n]
    R, G, B = [0.0] * n, [0.0] * n, [0.0] * n
    for k in range(n):
        e = es[k]
        if e:
            f = math.ldexp(1.0, e - 136)
            R[k], G[k], B[k] = (rs[k] + 0.5) * f, (gs[k] + 0.5) * f, (bs[k] + 0.5) * f
    return R, G, B


def texel_dir(x, y, W, H):
    """Photo-frame direction of equirect texel (x, y), the inverse of equirectUv()."""
    phi = ((x + 0.5) / W - 0.5) * 2 * math.pi
    lat = (0.5 - (y + 0.5) / H) * math.pi
    return math.cos(lat) * math.cos(phi), math.sin(lat), math.cos(lat) * math.sin(phi)


def sphere_blur(src, SW, SH, sigma, W, H):
    """Spherical Gaussian of angle sigma (radians), sampled at a W x H equirect, cut off at 3 sigma."""
    dirs = [texel_dir(x, y, SW, SH) for y in range(SH) for x in range(SW)]
    area = [math.cos((0.5 - (y + 0.5) / SH) * math.pi) for y in range(SH)]
    cut = math.cos(min(math.pi, 3 * sigma))
    out = []
    for y in range(H):
        for x in range(W):
            tx, ty, tz = texel_dir(x, y, W, H)
            lat = (0.5 - (y + 0.5) / H) * math.pi
            y0 = max(0, int(((0.5 - (lat + 3 * sigma) / math.pi)) * SH) - 1)
            y1 = min(SH, int(((0.5 - (lat - 3 * sigma) / math.pi)) * SH) + 2)
            r = g = b = wsum = 0.0
            for sy in range(y0, y1):
                base = sy * SW
                for sx in range(SW):
                    dx, dy, dz = dirs[base + sx]
                    c = tx * dx + ty * dy + tz * dz
                    if c < cut:
                        continue
                    a = math.acos(min(1.0, c))
                    w = math.exp(-a * a / (2 * sigma * sigma)) * area[sy]
                    sr, sg, sb = src[base + sx]
                    r += sr * w
                    g += sg * w
                    b += sb * w
                    wsum += w
            out.append((r / wsum, g / wsum, b / wsum))
    return out


def box_down(src, SW, SH, W, H):
    """Average every source texel into the target texel its centre falls in."""
    acc = [[0.0, 0.0, 0.0, 0] for _ in range(W * H)]
    for y in range(SH):
        ty = (y * H) // SH
        for x in range(SW):
            a = acc[ty * W + (x * W) // SW]
            r, g, b = src[y * SW + x]
            a[0] += r
            a[1] += g
            a[2] += b
            a[3] += 1
    return [(a[0] / a[3], a[1] / a[3], a[2] / a[3]) for a in acc]


def bake(hdr_b64_path, photo_bmp_path):
    """Build the STUDIO_DATA text from the page's two textures (see the STUDIO notes above)."""
    import base64
    import struct
    import zlib
    with open(hdr_b64_path, "rb") as f:
        raw = base64.b64decode(b"".join(f.read().split()))
    HW, HH, hdr = rgbe_pixels(raw)
    with open(photo_bmp_path, "rb") as f:
        bmp = f.read()
    off, = struct.unpack("<I", bmp[10:14])
    PW_, PH_ = struct.unpack("<ii", bmp[18:26])
    bpp, = struct.unpack("<H", bmp[28:30])
    if bpp not in (24, 32):
        raise SystemExit("PHOTO_BMP must be a 24- or 32-bit BMP (sips -s format bmp)")
    step = bpp // 8
    stride = (PW_ * step + 3) & ~3
    top_down = PH_ < 0
    PH_ = abs(PH_)

    def photo(x, y):
        x %= PW_
        y = min(PH_ - 1, max(0, y))
        o = off + (y if top_down else PH_ - 1 - y) * stride + x * step
        return bmp[o + 2], bmp[o + 1], bmp[o]

    band = bytearray()
    for y in range(BAND_H):
        v = BAND_V0 - (y + 0.5) / BAND_H * BAND_VS
        fy = (1 - v) * PH_ - 0.5
        y0 = math.floor(fy)
        wy = fy - y0
        prev = (0, 0, 0)
        for x in range(BAND_W):
            u = BAND_U0 + (x + 0.5) / BAND_W * BAND_US
            fx = u * PW_ - 0.5
            x0 = math.floor(fx)
            wx = fx - x0
            px = []
            for k in range(3):
                c00, c10 = photo(x0, y0)[k], photo(x0 + 1, y0)[k]
                c01, c11 = photo(x0, y0 + 1)[k], photo(x0 + 1, y0 + 1)[k]
                px.append(int((c00 * (1 - wx) + c10 * wx) * (1 - wy) + (c01 * (1 - wx) + c11 * wx) * wy + 0.5))
            band += bytes((px[k] - prev[k]) & 255 for k in range(3))   # left-neighbour delta, so zlib packs it
            prev = px
    base = box_down(hdr, HW, HH, ENV_W, ENV_H)
    small = box_down(base, ENV_W, ENV_H, 48, 24)
    blob = bytearray(b"TDRF1") + band + rgbe_encode(base)
    for mip, sigma, W, H in ENV_LEVELS:
        src, SW, SH = (base, ENV_W, ENV_H) if mip >= 3 else (small, 48, 24)
        blob += rgbe_encode(sphere_blur(src, SW, SH, sigma, W, H))
    text = base64.b64encode(zlib.compress(bytes(blob), 9)).decode()
    return "\n".join(text[i:i + 116] for i in range(0, len(text), 116))


class Studio:
    """The baked photo band (linear) and the HDR levels (linear), decoded once."""

    def __init__(self):
        import base64
        import zlib
        blob = zlib.decompress(base64.b64decode("".join(STUDIO_DATA.split())))
        if blob[:5] != b"TDRF1":
            raise SystemExit("STUDIO_DATA is damaged; rebuild it with --bake")
        p = 5
        lin = [srgb_to_linear(i / 255) for i in range(256)]
        n = BAND_W * BAND_H
        R, G, B = [0.0] * n, [0.0] * n, [0.0] * n
        for y in range(BAND_H):
            r = g = b = 0
            for x in range(BAND_W):
                k = y * BAND_W + x
                r = (r + blob[p]) & 255
                g = (g + blob[p + 1]) & 255
                b = (b + blob[p + 2]) & 255
                p += 3
                R[k], G[k], B[k] = lin[r], lin[g], lin[b]
        self.band = (R, G, B)
        self.env = {}
        n = ENV_W * ENV_H
        self.env_base = (ENV_W, ENV_H) + rgbe_decode(blob[p:p + 4 * n], n)
        p += 4 * n
        for mip, _sigma, W, H in ENV_LEVELS:
            self.env[mip] = (W, H) + rgbe_decode(blob[p:p + 4 * W * H], W * H)
            p += 4 * W * H
        for mip in range(5, 9):
            self.env[mip] = self.env_base

    def photo(self, dx, dy, dz):
        """The background photo in a world direction (bilinear in the band, linear light)."""
        u, v = photo_uv(dx, dy, dz)
        fx = ((u - BAND_U0) % 1.0) / BAND_US * BAND_W - 0.5
        fy = (BAND_V0 - v) / BAND_VS * BAND_H - 0.5
        x0, y0 = math.floor(fx), math.floor(fy)
        wx, wy = fx - x0, fy - y0
        x0, x1 = min(BAND_W - 1, max(0, x0)), min(BAND_W - 1, max(0, x0 + 1))
        y0, y1 = min(BAND_H - 1, max(0, y0)), min(BAND_H - 1, max(0, y0 + 1))
        out = []
        for ch in self.band:
            a = ch[y0 * BAND_W + x0] * (1 - wx) + ch[y0 * BAND_W + x1] * wx
            b = ch[y1 * BAND_W + x0] * (1 - wx) + ch[y1 * BAND_W + x1] * wx
            out.append(a * (1 - wy) + b * wy)
        return out


# ================================ RENDER ================================
# One terminal cell is an upper half block: two square pixels. The camera is the page's: at (0, 0, CAM_Z), looking
# down -z, vertical field of view FOV. Each frame:
#   1. the backdrop, as the page's transmission pass sees it: the photo (shown as photographed, toneMapped off) and
#      the text rows (toneMapped: false), in linear light;
#   2. every torus ray-traced per pixel (ray-torus quartic, nearest hit wins);
#   3. every glass pixel shaded with three.js r170's MeshPhysicalMaterial maths, ported from its shader chunks:
#      transmission (refract, step `thickness` into the glass, project, read the backdrop there, one IOR per colour
#      channel for dispersion), Fresnel (DFGApprox), environment reflection from the HDR's PMREM level for the pixel's
#      roughness, the key and glint lights (GGX), the clear coat, then ACES filmic tone mapping.
TV = math.tan((FOV / 2) * DEG2RAD)
CONTROL_QUARTIC = False     # --selftest-control sets it: a broken ray-torus quartic, so the self-check must fail
LUT_N = 16384
SRGB_LUT = [0] * (LUT_N + 1)
for _i in range(LUT_N + 1):
    _v = (_i + 0.5) / LUT_N if _i < LUT_N else 1.0
    _v = _v * 12.92 if _v <= 0.0031308 else math.pow(_v, 0.41666) * 1.055 - 0.055     # sRGBTransferOETF
    SRGB_LUT[_i] = min(255, int(_v * 255 + 0.5))
LIGHTS = []
for _hex, _amp, _pos in ((KEY_LIGHT[0], KEY_LIGHT[1], key_light_dir()), GLINT_L, GLINT_R):
    _n = 1 / math.sqrt(_pos[0] ** 2 + _pos[1] ** 2 + _pos[2] ** 2)
    LIGHTS.append(((_pos[0] * _n, _pos[1] * _n, _pos[2] * _n), tuple(c * _amp for c in hex_linear(_hex))))
EPS_ROUGH = 0.0525          # lights_physical_fragment: roughness floor
OUTLINE_LINE = 6            # paintRow: strokeText lineWidth, canvas pixels of a ROW_PX row


def solve_quartic(a, b, c, d):
    """Real roots of t^4 + a t^3 + b t^2 + c t + d = 0 (Ferrari), each polished by two Newton steps."""
    aa = a * a
    p = b - 0.375 * aa
    q = c - 0.5 * a * b + 0.125 * aa * a
    r = d - 0.25 * a * c + 0.0625 * aa * b - 0.01171875 * aa * aa
    ys = []
    if abs(q) < 1e-12:
        disc = p * p - 4 * r
        if disc >= 0:
            sd = math.sqrt(disc)
            for z in ((-p + sd) * 0.5, (-p - sd) * 0.5):
                if z >= 0:
                    rz = math.sqrt(z)
                    ys += [rz, -rz]
    else:
        # resolvent cubic m^3 + p m^2 + (p^2/4 - r) m - q^2/8 = 0, its largest root (positive when q != 0)
        c2, c1, c0 = p, 0.25 * p * p - r, -0.125 * q * q
        Q = (3 * c1 - c2 * c2) / 9
        R = (9 * c2 * c1 - 27 * c0 - 2 * c2 * c2 * c2) / 54
        D = Q * Q * Q + R * R
        if D >= 0:
            sD = math.sqrt(D)
            m = math.copysign(abs(R + sD) ** (1 / 3), R + sD) + math.copysign(abs(R - sD) ** (1 / 3), R - sD) - c2 / 3
        else:
            m = 2 * math.sqrt(-Q) * math.cos(math.acos(max(-1.0, min(1.0, R / math.sqrt(-Q * Q * Q)))) / 3) - c2 / 3
        if m <= 0:
            return []
        s = math.sqrt(2 * m)
        h = 0.5 * p + m
        k = q / (2 * s)
        for bb, cc in ((-s, h + k), (s, h - k)):
            disc = bb * bb - 4 * cc
            if disc >= 0:
                sd = math.sqrt(disc)
                ys += [(-bb + sd) * 0.5, (-bb - sd) * 0.5]
    out = []
    sh = 0.25 * a
    for y in ys:
        t = y - sh
        for _ in range(2):
            f = (((t + a) * t + b) * t + c) * t + d
            df = ((4 * t + 3 * a) * t + 2 * b) * t + c
            if df == 0:
                break
            t -= f / df
        out.append(t)
    return out


def torus_quartic(ox, oy, oz, dx, dy, dz):
    """Coefficients of |p|^2 + R^2 - r^2)^2 = 4 R^2 (x^2 + y^2) along o + t d (|d| = 1), the page's torus (axis z)."""
    R2, r2 = TORUS_R * TORUS_R, TORUS_TUBE * TORUS_TUBE
    f = ox * dx + oy * dy + oz * dz
    e = ox * ox + oy * oy + oz * oz - R2 - r2
    fa = 4 * R2
    c1 = 4 * f * e + 2 * fa * oz * dz
    if CONTROL_QUARTIC:
        c1 = -c1
    return 4 * f, 2 * e + 4 * f * f + fa * dz * dz, c1, e * e - fa * (r2 - oz * oz)


BOUND2 = (TORUS_R + TORUS_TUBE) ** 2


def ray_torus(ox, oy, oz, dx, dy, dz):
    """Nearest t >= 0 where o + t d (|d| = 1, object space) meets the torus, or None. The ray starts at its entry
    into the bounding sphere, which keeps the quartic well conditioned."""
    f = ox * dx + oy * dy + oz * dz
    m = ox * ox + oy * oy + oz * oz
    disc = f * f - (m - BOUND2)
    if disc < 0:
        return None
    sd = math.sqrt(disc)
    t0 = max(0.0, -f - sd)
    t1 = -f + sd
    if t1 < 0:
        return None
    sx, sy, sz = ox + t0 * dx, oy + t0 * dy, oz + t0 * dz
    best = None
    for t in solve_quartic(*torus_quartic(sx, sy, sz, dx, dy, dz)):
        if -1e-7 <= t <= t1 - t0 + 1e-7 and (best is None or t < best):
            best = t
    return None if best is None else t0 + max(0.0, best)


def torus_normal(px, py, pz):
    """Outward unit normal of the page's torus at object-space point p."""
    q = math.sqrt(px * px + py * py) or 1e-12
    k = 1 - TORUS_R / q
    nx, ny, nz = px * k, py * k, pz
    n = 1 / (math.sqrt(nx * nx + ny * ny + nz * nz) or 1e-12)
    return nx * n, ny * n, nz * n


def refract(ix, iy, iz, nx, ny, nz, eta):
    """GLSL refract(I, N, eta); the zero vector on total internal reflection."""
    dni = nx * ix + ny * iy + nz * iz
    k = 1 - eta * eta * (1 - dni * dni)
    if k < 0:
        return 0.0, 0.0, 0.0
    a = eta * dni + math.sqrt(k)
    return eta * ix - a * nx, eta * iy - a * ny, eta * iz - a * nz


def f_schlick(f0, f90, dot_vh):
    """r170 F_Schlick (the spherical-Gaussian form)."""
    fr = 2 ** ((-5.55473 * dot_vh - 6.98316) * dot_vh)
    return f0 * (1 - fr) + f90 * fr


def dfg_approx(dot_nv, roughness):
    """r170 DFGApprox: the split-sum scale and bias (fab.x, fab.y)."""
    rx = roughness * -1 + 1
    ry = roughness * -0.0275 + 0.0425
    rz = roughness * -0.572 + 1.04
    rw = roughness * 0.022 - 0.04
    a004 = min(rx * rx, 2 ** (-9.28 * dot_nv)) * rx + ry
    return -1.04 * a004 + rz, 1.04 * a004 + rw


def brdf_ggx(lx, ly, lz, vx, vy, vz, nx, ny, nz, f0, f90, roughness):
    """r170 BRDF_GGX (isotropic), scalar because the glass's specular colour is grey."""
    alpha = roughness * roughness
    hx, hy, hz = lx + vx, ly + vy, lz + vz
    hn = math.sqrt(hx * hx + hy * hy + hz * hz) or 1e-12
    hx, hy, hz = hx / hn, hy / hn, hz / hn
    dot_nl = min(1.0, max(0.0, nx * lx + ny * ly + nz * lz))
    dot_nv = min(1.0, max(0.0, nx * vx + ny * vy + nz * vz))
    dot_nh = min(1.0, max(0.0, nx * hx + ny * hy + nz * hz))
    dot_vh = min(1.0, max(0.0, vx * hx + vy * hy + vz * hz))
    F = f_schlick(f0, f90, dot_vh)
    a2 = alpha * alpha
    gv = dot_nl * math.sqrt(a2 + (1 - a2) * dot_nv * dot_nv)
    gl = dot_nv * math.sqrt(a2 + (1 - a2) * dot_nl * dot_nl)
    V = 0.5 / max(gv + gl, 1e-6)
    den = dot_nh * dot_nh * (a2 - 1) + 1
    D = (1 / math.pi) * a2 / (den * den)
    return F * (V * D)


def roughness_to_mip(r):
    """cube_uv_reflection_fragment roughnessToMip (r170)."""
    if r >= 0.8:
        return (1.0 - r) * (-1.0 - -2.0) / (1.0 - 0.8) + -2.0
    if r >= 0.4:
        return (0.8 - r) * (2.0 - -1.0) / (0.8 - 0.4) + -1.0
    if r >= 0.305:
        return (0.4 - r) * (3.0 - 2.0) / (0.4 - 0.305) + 2.0
    if r >= 0.21:
        return (0.305 - r) * (4.0 - 3.0) / (0.305 - 0.21) + 3.0
    return -2.0 * math.log2(1.16 * r)


def aces(r, g, b):
    """r170 ACESFilmicToneMapping, exposure 1 (renderer.toneMappingExposure, l.147), then saturate."""
    r, g, b = r / 0.6, g / 0.6, b / 0.6
    r, g, b = (0.59719 * r + 0.35458 * g + 0.04823 * b, 0.07600 * r + 0.90834 * g + 0.01566 * b,
               0.02840 * r + 0.13383 * g + 0.83777 * b)
    r = (r * (r + 0.0245786) - 0.000090537) / (r * (0.983729 * r + 0.4329510) + 0.238081)
    g = (g * (g + 0.0245786) - 0.000090537) / (g * (0.983729 * g + 0.4329510) + 0.238081)
    b = (b * (b + 0.0245786) - 0.000090537) / (b * (0.983729 * b + 0.4329510) + 0.238081)
    r, g, b = (1.60475 * r - 0.53108 * g - 0.07367 * b, -0.10208 * r + 1.10813 * g - 0.00605 * b,
               -0.00327 * r - 0.07276 * g + 1.07602 * b)
    return min(1.0, max(0.0, r)), min(1.0, max(0.0, g)), min(1.0, max(0.0, b))


class Env:
    """The HDR as three.js samples it for the glass: equirect levels per PMREM mip, turned by VIEW_YAW."""

    def __init__(self, studio):
        self.levels = studio.env
        self.c, self.s = math.cos(-VIEW_YAW), math.sin(-VIEW_YAW)

    def sample(self, dx, dy, dz, mip):
        """textureCubeUV(envMap, envMapRotation * dir, roughness), mip already from roughnessToMip; linear rgb."""
        x = self.c * dx + self.s * dz
        z = -self.s * dx + self.c * dz
        u = math.atan2(z, x) * (1 / (2 * math.pi)) + 0.5
        v = math.asin(max(-1.0, min(1.0, dy))) * (1 / math.pi) + 0.5
        mip = min(8.0, max(-2.0, mip))
        mi = math.floor(mip)
        mf = mip - mi
        c0 = self._bilinear(self.levels[mi], u, v)
        if mf == 0 or mi >= 5:
            return c0
        c1 = self._bilinear(self.levels[mi + 1], u, v)
        return (c0[0] + (c1[0] - c0[0]) * mf, c0[1] + (c1[1] - c0[1]) * mf, c0[2] + (c1[2] - c0[2]) * mf)

    @staticmethod
    def _bilinear(level, u, v):
        W, H, R, G, B = level
        fx = u * W - 0.5
        fy = (1 - v) * H - 0.5
        x0, y0 = math.floor(fx), math.floor(fy)
        wx, wy = fx - x0, fy - y0
        xa, xb = x0 % W, (x0 + 1) % W
        ya, yb = min(H - 1, max(0, y0)), min(H - 1, max(0, y0 + 1))
        i00, i10, i01, i11 = ya * W + xa, ya * W + xb, yb * W + xa, yb * W + xb
        w00, w10, w01, w11 = (1 - wx) * (1 - wy), wx * (1 - wy), (1 - wx) * wy, wx * wy
        return (R[i00] * w00 + R[i10] * w10 + R[i01] * w01 + R[i11] * w11,
                G[i00] * w00 + G[i10] * w10 + G[i01] * w01 + G[i11] * w11,
                B[i00] * w00 + B[i10] * w10 + B[i01] * w01 + B[i11] * w11)


class View:
    """Everything that depends only on the terminal size: pixel rays and the photo behind them."""

    def __init__(self, cols, rows, studio):
        self.cols, self.rows = cols, rows
        PW, PH = cols, rows * 2
        self.PW, self.PH = PW, PH
        self.aspect = PW / PH
        self.AX = [((px + 0.5) / PW * 2 - 1) * TV * self.aspect for px in range(PW)]
        self.AY = [(1 - (py + 0.5) / PH * 2) * TV for py in range(PH)]
        # The background through the camera, 2 x 2 samples a pixel (the GPU's mipmapped lookup averages the 4k photo).
        n = PW * PH
        R, G, B = [0.0] * n, [0.0] * n, [0.0] * n
        for py in range(PH):
            for px in range(PW):
                acc = [0.0, 0.0, 0.0]
                for sy in (0.25, 0.75):
                    ay = (1 - (py + sy) / PH * 2) * TV
                    for sx in (0.25, 0.75):
                        ax = ((px + sx) / PW * 2 - 1) * TV * self.aspect
                        k = 1 / math.sqrt(ax * ax + ay * ay + 1)
                        c = studio.photo(ax * k, ay * k, -k)
                        acc[0] += c[0]
                        acc[1] += c[1]
                        acc[2] += c[2]
                i = py * PW + px
                R[i], G[i], B[i] = acc[0] * 0.25, acc[1] * 0.25, acc[2] * 0.25
        self.BG = (R, G, B)
        self.text_key = None
        self.text_layer = None


class TextLayer:
    """The text rows as coverage tables at screen resolution, built once per text and size.
    paintRow draws `text + '   ·   '` from x = 0 with textBaseline 'middle' at ROW_PX / 2; one tile repeats along
    the row. Here a tile is cut into Q samples a screen pixel, each the ink area under a one-pixel box."""
    Q = 4

    def __init__(self, view, page):
        PW, PH = view.PW, view.PH
        rows = page.text_rows
        n = len(rows)
        s = (page.text.strip() or " ") + "   \u00b7   "
        F = ROW_PX * 0.62
        unit = CAP_EM * F / 7                    # canvas pixels per font unit
        base = ROW_PX / 2 + MID_DROP * F          # baseline, canvas pixels from the row top
        c_width = rows[0].c_width
        scale = PH / (n * ROW_PX)                 # screen pixels per canvas pixel (square, both axes)
        L = c_width * scale                       # one tile, in screen pixels
        N = max(1, int(L * self.Q))
        self.L, self.N = L, N
        # ink rectangles in canvas pixels, emboldened half a unit to the right
        rects = []
        pen = 0.0
        for ch in s:
            if ch == " ":
                pen += SPACE_UNITS * unit
                continue
            g = glyph(ch)
            for k, rowbits in enumerate(g):
                y0, y1 = base - (7 - k) * unit, base - (6 - k) * unit
                j = 0
                while j < len(rowbits):
                    if rowbits[j] == "#":
                        j0 = j
                        while j < len(rowbits) and rowbits[j] == "#":
                            j += 1
                        rects.append((pen + j0 * unit, pen + (j + 0.5) * unit, y0, y1))
                    else:
                        j += 1
            pen += (len(g[0]) + 1) * unit
        stroke = 1.5 * unit
        self.outline_k = min(1.0, 2 * OUTLINE_LINE / (stroke + OUTLINE_LINE))
        # per text row: the pixel rows it touches and, for each, coverage across one tile
        self.rows = []
        for i in range(n):
            top, bot = i * PH / n, (i + 1) * PH / n
            bands = []
            for py in range(int(math.floor(top)), min(PH, int(math.ceil(bot)))):
                cov = [0.0] * N
                for x0, x1, y0, y1 in rects:
                    sy0 = max(py, top + y0 * scale)
                    sy1 = min(py + 1, top + y1 * scale)
                    if sy1 <= sy0:
                        continue
                    h = sy1 - sy0
                    ax, bx = x0 * scale, x1 * scale
                    # samples j cover the screen box [j*L/N - 0.5, j*L/N + 0.5]; add the overlap with [ax, bx]
                    j_lo = int(math.floor((ax - 0.5) * N / L))
                    j_hi = int(math.ceil((bx + 0.5) * N / L))
                    for j in range(j_lo, j_hi + 1):
                        cx = j * L / N
                        ov = min(cx + 0.5, bx) - max(cx - 0.5, ax)
                        if ov > 0:
                            cov[j % N] += ov * h
                bands.append((py, [min(1.0, c) for c in cov]))
            self.rows.append(bands)


def backdrop(view, page):
    """The photo with the text rows over it: what the page's transmission pass renders, linear light."""
    key = (page.text, len(page.text_rows), view.PW, view.PH, page.text_rows[0].c_width)
    if view.text_key != key:
        view.text_layer, view.text_key = TextLayer(view, page), key
    tl = view.text_layer
    PW, PH = view.PW, view.PH
    R, G, B = view.BG[0][:], view.BG[1][:], view.BG[2][:]
    white = (1.0, 1.0, 1.0)
    L, N = tl.L, tl.N
    for row, bands in zip(page.text_rows, tl.rows):
        cr, cg, cb = white if row.solid else hex_linear(int(row.tone[1:], 16))
        k = 1.0 if row.solid else tl.outline_k
        # tile position of pixel px's centre: frac((0.5 - 0.5 / 1.02) * repeat + offset + (px + 0.5) * repeat / rowsW')
        rep = row.repeat
        start = ((0.5 - 0.5 / 1.02) * rep + row.offset + 0.5 * rep / (1.02 * PW)) % 1.0
        step = rep / (1.02 * PW)
        idx = [int(((start + px * step) % 1.0) * N) % N for px in range(PW)]
        for py, cov in bands:
            o = py * PW
            for px in range(PW):
                a = cov[idx[px]]
                if a > 0:
                    a *= k
                    i = o + px
                    R[i] += (cr - R[i]) * a
                    G[i] += (cg - G[i]) * a
                    B[i] += (cb - B[i]) * a
    return R, G, B


def mip_chain(R, G, B, W, H, levels):
    """The backdrop and its 2 x 2 box mips (the transmission target's mipmaps), as (W, H, R, G, B)."""
    out = [(W, H, R, G, B)]
    for _ in range(levels):
        if W == 1 and H == 1:
            break
        w2, h2 = max(1, W // 2), max(1, H // 2)
        r2, g2, b2 = [0.0] * (w2 * h2), [0.0] * (w2 * h2), [0.0] * (w2 * h2)
        for y in range(h2):
            ya, yb = min(H - 1, 2 * y), min(H - 1, 2 * y + 1)
            for x in range(w2):
                xa, xb = min(W - 1, 2 * x), min(W - 1, 2 * x + 1)
                i = y * w2 + x
                a, b, c, d = ya * W + xa, ya * W + xb, yb * W + xa, yb * W + xb
                r2[i] = (R[a] + R[b] + R[c] + R[d]) * 0.25
                g2[i] = (G[a] + G[b] + G[c] + G[d]) * 0.25
                b2[i] = (B[a] + B[b] + B[c] + B[d]) * 0.25
        W, H, R, G, B = w2, h2, r2, g2, b2
        out.append((W, H, R, G, B))
    return out


def sample_channel(level, ch, u, v):
    """Bilinear lookup of one channel at texture uv (v = 0 at the bottom, as a WebGL render target), edge clamped."""
    W, H = level[0], level[1]
    C = level[2 + ch]
    fx = u * W - 0.5
    fy = (1 - v) * H - 0.5
    x0, y0 = math.floor(fx), math.floor(fy)
    wx, wy = fx - x0, fy - y0
    xa, xb = min(W - 1, max(0, x0)), min(W - 1, max(0, x0 + 1))
    ya, yb = min(H - 1, max(0, y0)), min(H - 1, max(0, y0 + 1))
    return ((C[ya * W + xa] * (1 - wx) + C[ya * W + xb] * wx) * (1 - wy)
            + (C[yb * W + xa] * (1 - wx) + C[yb * W + xb] * wx) * wy)


def trace_rings(view, page, stride):
    """Ray-trace every torus; return {pixel index: (t, ring index, world normal, world point)} for the nearest hits."""
    PW, PH, AX, AY = view.PW, view.PH, view.AX, view.AY
    hits = {}
    for ri, ring in enumerate(page.rings):
        s = ring.scale
        if s < 1e-4:
            continue
        M = euler_xyz(*ring.rot)
        px_, py_, pz_ = ring.pos
        # object-space camera: R^T (cam - p) / s
        cx, cy, cz = -px_, -py_, CAM_Z - pz_
        ox = (M[0][0] * cx + M[1][0] * cy + M[2][0] * cz) / s
        oy = (M[0][1] * cx + M[1][1] * cy + M[2][1] * cz) / s
        oz = (M[0][2] * cx + M[1][2] * cy + M[2][2] * cz) / s
        # screen box of the bounding sphere (radius 1.4 s): the planes x = k z (and y = k z) that touch it
        dist = CAM_Z - pz_
        rad = (TORUS_R + TORUS_TUBE) * s
        if dist <= rad * 1.01:
            continue
        ext = []
        for c in (px_, py_):
            a, h = math.atan2(c, dist), math.asin(rad / math.sqrt(c * c + dist * dist))
            ext.append((math.tan(max(-1.5, a - h)), math.tan(min(1.5, a + h))))
        x0 = int(math.floor((ext[0][0] / (TV * view.aspect) + 1) * 0.5 * PW)) - 1
        x1 = int(math.ceil((ext[0][1] / (TV * view.aspect) + 1) * 0.5 * PW)) + 1
        y0 = int(math.floor((1 - ext[1][1] / TV) * 0.5 * PH)) - 1
        y1 = int(math.ceil((1 - ext[1][0] / TV) * 0.5 * PH)) + 1
        x0, x1, y0, y1 = max(0, x0), min(PW - 1, x1), max(0, y0), min(PH - 1, y1)
        x0 -= x0 % stride
        for py in range(y0, y1 + 1):
            ay = AY[py]
            for px in range(x0, x1 + 1, stride):
                ax = AX[px]
                k = 1 / math.sqrt(ax * ax + ay * ay + 1)
                dx, dy, dz = ax * k, ay * k, -k
                ex = M[0][0] * dx + M[1][0] * dy + M[2][0] * dz
                ey = M[0][1] * dx + M[1][1] * dy + M[2][1] * dz
                ez = M[0][2] * dx + M[1][2] * dy + M[2][2] * dz
                t = ray_torus(ox, oy, oz, ex, ey, ez)
                if t is None:
                    continue
                tw = t * s
                i = py * PW + px
                old = hits.get(i)
                if old is not None and old[0] <= tw:
                    continue
                nx, ny, nz = torus_normal(ox + t * ex, oy + t * ey, oz + t * ez)
                wn = (M[0][0] * nx + M[0][1] * ny + M[0][2] * nz, M[1][0] * nx + M[1][1] * ny + M[1][2] * nz,
                      M[2][0] * nx + M[2][1] * ny + M[2][2] * nz)
                hits[i] = (tw, ri, wn, (dx * tw, dy * tw, CAM_Z + dz * tw), (dx, dy, dz))
    return hits


def shade_glass(view, page, env, hits, back, stride):
    """r170 MeshPhysicalMaterial (transmission 1, clearcoat 1) for every hit pixel; returns {pixel: (r, g, b)} sRGB 0..1."""
    PW, PH = view.PW, view.PH
    gl = page.glass
    ior, thick, disp = gl["ior"], gl["thickness"], gl["dispersion"]
    f0 = min(((ior - 1) / (ior + 1)) ** 2, 1.0) * SPECULAR_INTENSITY
    half = (ior - 1) * 0.025 * disp
    iors = (ior - half, ior, ior + half)
    lod_base = math.log2(PW)
    rough_max = 1.0
    chain = mip_chain(back[0], back[1], back[2], PW, PH, int(math.ceil(lod_base * rough_max)) + 1)
    out = {}
    for i, (tw, ri, (nx, ny, nz), (wx, wy, wz), (dx, dy, dz)) in hits.items():
        s = page.rings[ri].scale
        px, py = i % PW, i // PW
        # geometryRoughness: the largest change of the normal to the next pixel across or down (dFdx, dFdy)
        g = 0.0
        for j, sep in ((i + stride, stride), (i - stride, stride), (i + PW, 1), (i - PW, 1)):
            if sep == stride and (j // PW != py):
                continue
            h = hits.get(j)
            if h is not None and h[1] == ri:
                n2 = h[2]
                g = max(g, abs(n2[0] - nx) / sep, abs(n2[1] - ny) / sep, abs(n2[2] - nz) / sep)
        rough = min(max(gl["roughness"], EPS_ROUGH) + g, 1.0)
        ccr = min(max(CLEARCOAT_ROUGHNESS, EPS_ROUGH) + g, 1.0)
        vx, vy, vz = -dx, -dy, -dz
        ndv = nx * vx + ny * vy + nz * vz
        dot_nv = min(1.0, max(0.0, ndv))
        fx, fy = dfg_approx(dot_nv, rough)
        fss = f0 * fx + fy                                   # FssEss, and EnvironmentBRDF for the transmission
        ess = fx + fy
        ems = 1 - ess
        favg = f0 + (1 - f0) * 0.047619
        fms = fss * favg / (1 - ems * favg)
        # reflect(-v, n), bent toward the normal by roughness^2 (getIBLRadiance)
        rx, ry, rz = -vx + 2 * ndv * nx, -vy + 2 * ndv * ny, -vz + 2 * ndv * nz
        a = rough * rough
        bx, by, bz = rx + (nx - rx) * a, ry + (ny - ry) * a, rz + (nz - rz) * a
        bn = 1 / (math.sqrt(bx * bx + by * by + bz * bz) or 1e-12)
        rad = env.sample(bx * bn, by * bn, bz * bn, roughness_to_mip(rough))
        if ccr == rough:
            ccrad = rad
        else:
            a = ccr * ccr
            bx, by, bz = rx + (nx - rx) * a, ry + (ny - ry) * a, rz + (nz - rz) * a
            bn = 1 / (math.sqrt(bx * bx + by * by + bz * bz) or 1e-12)
            ccrad = env.sample(bx * bn, by * bn, bz * bn, roughness_to_mip(ccr))
        irr = env.sample(nx, ny, nz, -2.0)                   # getIBLIrradiance / PI: textureCubeUV(..., 1.0)
        ei = ENV_INTENSITY
        spec = [rad[c] * ei * fss + fms * ems * irr[c] * ei for c in range(3)]
        ccspec = [0.0, 0.0, 0.0]
        for (lx, ly, lz), col in LIGHTS:
            dot_nl = nx * lx + ny * ly + nz * lz
            if dot_nl <= 0:
                continue
            if ccr == rough:     # same lobe: BRDF_GGX's V * D is shared, only F_Schlick's F0 differs (0.04 coat)
                vd = brdf_ggx(lx, ly, lz, vx, vy, vz, nx, ny, nz, 1.0, 1.0, rough)
                hx, hy, hz = lx + vx, ly + vy, lz + vz
                dot_vh = min(1.0, max(0.0, (vx * hx + vy * hy + vz * hz) / (math.sqrt(hx * hx + hy * hy + hz * hz) or 1e-12)))
                fr = 2 ** ((-5.55473 * dot_vh - 6.98316) * dot_vh)
                bs = vd * (f0 * (1 - fr) + fr) * dot_nl
                bc = vd * (0.04 * (1 - fr) + fr) * dot_nl
            else:
                bs = brdf_ggx(lx, ly, lz, vx, vy, vz, nx, ny, nz, f0, 1.0, rough) * dot_nl
                bc = brdf_ggx(lx, ly, lz, vx, vy, vz, nx, ny, nz, 0.04, 1.0, ccr) * dot_nl
            for c in range(3):
                spec[c] += col[c] * bs
                ccspec[c] += col[c] * bc
        # transmission: one refracted step of `thickness` (times the ring's scale) per channel, read where it lands
        trans = [0.0, 0.0, 0.0]
        for c in range(3):
            et = 1 / iors[c]
            qx, qy, qz = refract(dx, dy, dz, nx, ny, nz, et)
            qn = math.sqrt(qx * qx + qy * qy + qz * qz) or 1e-12
            k = thick * s / qn
            ex, ey, ez = wx + qx * k, wy + qy * k, wz + qz * k
            dz_ = CAM_Z - ez
            u = (ex / dz_ / (TV * view.aspect) + 1) * 0.5
            v = (ey / dz_ / TV + 1) * 0.5
            lod = lod_base * rough * min(1.0, max(0.0, iors[c] * 2 - 2))
            li = int(lod)
            lf = lod - li
            li = min(li, len(chain) - 1)
            val = sample_channel(chain[li], c, u, v)
            if lf > 0 and li + 1 < len(chain):
                val += (sample_channel(chain[li + 1], c, u, v) - val) * lf
            trans[c] = val
        cfx, cfy = dfg_approx(dot_nv, ccr)
        ccenv = 0.04 * cfx + cfy                             # EnvironmentBRDF(n, v, clearcoatF0 0.04, F90 1, ...)
        fcc = f_schlick(0.04, 1.0, dot_nv)
        col = []
        for c in range(3):
            o = (1 - fss) * trans[c] + spec[c]
            o = o * (1 - CLEARCOAT * fcc) + (ccspec[c] + ccrad[c] * ei * ccenv) * CLEARCOAT
            col.append(o)
        out[i] = aces(*col)
    return out


AA_OFFSETS = ((-0.125, -0.375), (0.375, -0.125), (-0.375, 0.125), (0.125, 0.375))   # 4x MSAA's rotated grid


def antialias(view, page, hits, glass, stride):
    """The page renders with antialias: true. Pixels on a torus silhouette get 4 sub-pixel rays; the share that hits
    any torus is how much of the glass colour they show (MSAA resolves the stored sRGB values, so blending is done
    there). Silhouette pixels the centre ray missed borrow the colour of a neighbour that hit. Sub-pixel rays only
    test the tori hit in the pixel's 3 x 3 neighbourhood."""
    PW, PH = view.PW, view.PH
    xf = {}
    for ri, ring in enumerate(page.rings):
        s = ring.scale
        if s < 1e-4:
            continue
        M = euler_xyz(*ring.rot)
        cx, cy, cz = -ring.pos[0], -ring.pos[1], CAM_Z - ring.pos[2]
        xf[ri] = (M, (M[0][0] * cx + M[1][0] * cy + M[2][0] * cz) / s, (M[0][1] * cx + M[1][1] * cy + M[2][1] * cz) / s,
                  (M[0][2] * cx + M[1][2] * cy + M[2][2] * cz) / s)
    edge = set()
    for i in hits:
        x = i % PW
        for j, ok in ((i - stride, x >= stride), (i + stride, x + stride < PW), (i - PW, i >= PW), (i + PW, i + PW < PW * PH)):
            if ok and j not in hits:
                edge.add(i)
                edge.add(j)
    cov = {}
    for i in edge:
        px, py = i % PW, i // PW
        near = []
        for yy in (py - 1, py, py + 1):
            for xx in (px - stride, px, px + stride):
                h = hits.get(yy * PW + xx) if 0 <= yy < PH and 0 <= xx < PW else None
                if h is not None and h[1] not in near:
                    near.append(h[1])
        tests = [xf[ri] for ri in near if ri in xf]
        n = 0
        for ox_, oy_ in AA_OFFSETS:
            ax = ((px + 0.5 + ox_ * stride) / PW * 2 - 1) * TV * view.aspect
            ay = (1 - (py + 0.5 + oy_) / PH * 2) * TV
            k = 1 / math.sqrt(ax * ax + ay * ay + 1)
            dx, dy, dz = ax * k, ay * k, -k
            for M, ox, oy, oz in tests:
                if ray_torus(ox, oy, oz, M[0][0] * dx + M[1][0] * dy + M[2][0] * dz, M[0][1] * dx + M[1][1] * dy + M[2][1] * dz,
                             M[0][2] * dx + M[1][2] * dy + M[2][2] * dz) is not None:
                    n += 1
                    break
        if n == 4:
            continue
        col = glass.get(i)
        if col is None:
            for j in (i - stride, i + stride, i - PW, i + PW):
                if j in glass and abs(j % PW - px) <= stride:
                    col = glass[j]
                    break
        if col is not None:
            cov[i] = (n / 4, col)
    return cov


def render(view, page, studio_env, stride=1):
    """Paint one frame: (R, G, B) linear backdrop, {pixel: tone-mapped rgb} glass, {pixel: (coverage, rgb)} edges."""
    back = backdrop(view, page)
    hits = trace_rings(view, page, stride)
    glass = shade_glass(view, page, studio_env, hits, back, stride)
    edges = antialias(view, page, hits, glass, stride)
    if stride == 2:
        widen(view, glass, edges)
    return back, glass, edges


def widen(view, glass, edges):
    """Half width: every traced column also fills the column to its right."""
    PW = view.PW
    for d in (glass, edges):
        for i in list(d):
            if (i % PW) + 1 < PW and (i + 1) not in d:
                d[i + 1] = d[i]


def to_bytes(view, back, glass, edges):
    lut, n = SRGB_LUT, LUT_N
    r8 = [lut[min(n, int(v * n))] for v in back[0]]
    g8 = [lut[min(n, int(v * n))] for v in back[1]]
    b8 = [lut[min(n, int(v * n))] for v in back[2]]
    for i, (r, g, b) in glass.items():
        r8[i], g8[i], b8[i] = lut[min(n, int(r * n))], lut[min(n, int(g * n))], lut[min(n, int(b * n))]
    for i, (c, (r, g, b)) in edges.items():
        ra, ga, ba = lut[min(n, int(back[0][i] * n))], lut[min(n, int(back[1][i] * n))], lut[min(n, int(back[2][i] * n))]
        r8[i] = int(ra + (lut[min(n, int(r * n))] - ra) * c + 0.5)
        g8[i] = int(ga + (lut[min(n, int(g * n))] - ga) * c + 0.5)
        b8[i] = int(ba + (lut[min(n, int(b * n))] - ba) * c + 0.5)
    return r8, g8, b8


# ================================ checks: the twin dump ================================
DUMP_W, DUMP_H = 120, 76


def dump_events(step):
    """The scripted panel / pointer / window events of the twin run, by step number (the same list as js-twin.mjs)."""
    return {60: ("count", 5), 150: ("motion", "fixed"), 200: ("tilt", (0.3, -0.2)), 260: ("count", 8),
            330: ("motion", "roam"), 400: ("resize", (200, 60)), 470: ("count", 2), 520: ("text", "torus"),
            560: ("still", True), 580: ("still", False), 590: ("tilt", (-0.45, 0.5))}.get(step)


def dump_ring(r):
    return [r.pos[0], r.pos[1], r.pos[2], r.heading[0], r.heading[1], r.wander, r.rot[0], r.rot[1], r.rot[2],
            r.scale, r.pace, r.spin, r.yaw]


def dump(steps):
    """JSON lines of the page logic for the twin comparison (checks/js-twin.mjs runs the same steps in the page's code)."""
    out = []
    texts = [(t.strip() or " ") + "   \u00b7   " for t in (TEXT_DEFAULT, "torus")]
    out.append(json.dumps({"measure": {s: measure_text(s) for s in texts}}))
    dirs = [(0, 0, -1), (1, 0, 0), (0.3, 0.2, -0.93), (-0.6, -0.1, -0.79), (0.1, 0.95, 0.2), (0, 0, 1)]
    uv = []
    for d in dirs:
        n = 1 / math.sqrt(d[0] ** 2 + d[1] ** 2 + d[2] ** 2)
        uv.append(list(photo_uv(d[0] * n, d[1] * n, d[2] * n)))
    out.append(json.dumps({"view_yaw": VIEW_YAW, "photo_uv": uv, "key": list(key_light_dir()),
                           "euler": [[list(row) for row in euler_xyz(*e)] for e in ((0.3, -1.1, 0.4), (2.5, 0.7, -0.2), (-4.0, 3.0, 1.0))]}))
    pg = Page(mulberry32(SEED), DUMP_W / DUMP_H, count=1, motion="roam")
    for n in range(1, steps + 1):
        ev = dump_events(n)
        if ev:
            kind, val = ev
            if kind == "count":
                pg.set_count(val)
            elif kind == "motion":
                pg.set_motion(val)
            elif kind == "tilt":
                pg.tilt_target = [val[0], val[1]]
            elif kind == "resize":
                pg.resize(val[0] / val[1])
            elif kind == "text":
                pg.set_text(val)
            elif kind == "still":
                pg.still = val
        pg.step(0.07 if n % 97 == 0 else 1 / 30)
        out.append(json.dumps({
            "n": n, "rings": [dump_ring(r) for r in pg.rings], "tilt": pg.tilt, "bounds": pg.bounds,
            "sizes": [pg.sizes["fixed"], pg.sizes["roam"]], "speed": pg.speed, "front": [pg.front["w"], pg.front["h"]],
            "spots": pg.fixed_spots, "rowH": pg.row_h, "rowsW": pg.rows_w,
            "rows": [[r.offset, r.rate, r.repeat, r.y, r.solid, r.dir, r.tone, r.c_width] for r in pg.text_rows],
        }))
    return out


def selftest():
    ok = True

    def report(name, passed, detail):
        nonlocal ok
        ok = ok and passed
        print("%s  %s: %s" % ("PASS" if passed else "FAIL", name, detail))

    def close(a, b, tol=1e-9):
        return a is not None and b is not None and abs(a - b) <= tol

    # 1. Ray-torus against analytic cases (object space: axis z, R = 1, r = 0.4, hole radius 0.6).
    cases = [
        ("along x through the centre", (-5, 0, 0), (1, 0, 0), 5 - 1.4),
        ("down the axis (through the hole)", (0, 0, 5), (0, 0, -1), None),
        ("down the tube's centre line (x = 1)", (1, 0, 5), (0, 0, -1), 5 - 0.4),
        ("parallel to the axis at x = 1.2", (1.2, 0, 3), (0, 0, -1), 3 - math.sqrt(0.16 - 0.04)),
        ("along y at z = 0.3", (0, -4, 0.3), (0, 1, 0), 4 - (1 + math.sqrt(0.16 - 0.09))),
        ("just outside the rim (x = 1.41)", (1.41, 0, 5), (0, 0, -1), None),
        ("inside the hole, clear of the tube (x = 0.59)", (0.59, 0, 5), (0, 0, -1), None),
    ]
    bad = []
    for name, o, d, want in cases:
        got = ray_torus(*o, *d)
        if not ((want is None and got is None) or close(got, want)):
            bad.append("%s: got %s, want %s" % (name, got, want))
    report("ray-torus analytic cases", not bad, "; ".join(bad) if bad else "%d cases exact to 1e-9" % len(cases))

    # 2. Random rays: every hit lies on the torus, and nothing nearer does (checked by fine marching).
    rng = mulberry32(5)
    worst, missed, wrong, hits = 0.0, 0, 0, 0
    for _ in range(400):
        th, ph = rng() * 2 * math.pi, math.acos(rng() * 2 - 1)
        o = (4 * math.sin(ph) * math.cos(th), 4 * math.sin(ph) * math.sin(th), 4 * math.cos(ph))
        tx, ty, tz = (rng() - 0.5) * 2.4, (rng() - 0.5) * 2.4, (rng() - 0.5) * 0.8
        d = (tx - o[0], ty - o[1], tz - o[2])
        n = 1 / math.sqrt(d[0] ** 2 + d[1] ** 2 + d[2] ** 2)
        d = (d[0] * n, d[1] * n, d[2] * n)
        t = ray_torus(*o, *d)

        def implicit(tt):
            x, y, z = o[0] + tt * d[0], o[1] + tt * d[1], o[2] + tt * d[2]
            q = math.sqrt(x * x + y * y)
            return (q - TORUS_R) ** 2 + z * z - TORUS_TUBE ** 2      # < 0 inside the tube
        first = None
        for k in range(1, 8001):
            if implicit(k * 0.001) < 0:
                first = k * 0.001
                break
        if t is not None:
            hits += 1
            worst = max(worst, abs(implicit(t)))
            if first is None or abs(first - t) > 0.0011:
                wrong += 1
        elif first is not None:
            missed += 1
    report("ray-torus random rays", worst < 1e-9 and missed == 0 and wrong == 0,
           "%d of 400 hit, |surface error| max %.1e, %d missed, %d not the nearest hit" % (hits, worst, missed, wrong))

    # 3. Fresnel at 0 degrees: the material's F0 is ((n-1)/(n+1))^2, from the Fresnel equations at normal incidence,
    #    and r170's F_Schlick gives it back at dot(v, h) = 1 (its spherical-Gaussian term leaves 2^-12.5 there).
    bad = []
    for n_ in (1.25, 1.5, 2.333):
        ci, ct = 1.0, 1.0
        rs = (ci - n_ * ct) / (ci + n_ * ct)
        rp = (n_ * ci - ct) / (n_ * ci + ct)
        fresnel = 0.5 * (rs * rs + rp * rp)
        f0 = ((n_ - 1) / (n_ + 1)) ** 2
        fs = f_schlick(f0, 1.0, 1.0)
        if not close(fresnel, f0, 1e-15) or abs(fs - f0) > 2 ** -12.5 + 1e-15:
            bad.append("n %.3f: equations %.6f, F0 %.6f, F_Schlick %.6f" % (n_, fresnel, f0, fs))
    f0 = ((1.25 - 1) / 2.25) ** 2
    report("Fresnel at normal incidence", not bad, "; ".join(bad) if bad else
           "IOR 1.25: F0 = %.6f = ((n-1)/(n+1))^2, F_Schlick(F0, 1, 1) = %.6f" % (f0, f_schlick(f0, 1.0, 1.0)))

    # 4. Refraction obeys Snell's law: sin(out) = sin(in) / n, the ray stays in the plane, TIR gives zero.
    worst = 0.0
    for k in range(1, 90):
        th = math.radians(k)
        ix, iy, iz = math.sin(th), 0.0, -math.cos(th)
        for n_ in (1.0, 1.25, 2.333):
            qx, qy, qz = refract(ix, iy, iz, 0, 0, 1, 1 / n_)
            worst = max(worst, abs(math.hypot(qx, qy) - math.sin(th) / n_), abs(qy), abs(qx * qx + qy * qy + qz * qz - 1))
    tir = refract(math.sin(math.radians(60)), 0, -math.cos(math.radians(60)), 0, 0, 1, 1.25)
    report("refraction obeys Snell", worst < 1e-12 and tir == (0.0, 0.0, 0.0),
           "max error %.1e over 1-89 deg at n 1, 1.25, 2.333; 60 deg out of n 1.25 is total internal reflection" % worst)

    # 5. The page's layout(): Fixed tori never overlap and stay on screen; Roaming tori touch, never cross, the edge.
    bad = 0
    cases = 0
    for aspect in (16 / 9, 9 / 16, 1, 21 / 9, 9 / 19.5, 120 / 76, 3):
        pg = Page(mulberry32(1), aspect)
        for n_ in range(1, 9):
            pg.set_count(n_)
            fw, fh = pg.front["w"], pg.front["h"]
            rf, rr = 1.4 * pg.sizes["fixed"], 1.4 * pg.sizes["roam"]
            sp = pg.fixed_spots
            cases += 1
            if len(sp) != n_ or abs(pg.bounds[0] + rr - fw / 2) > 1e-9 or abs(pg.bounds[1] + rr - fh / 2) > 1e-9:
                bad += 1
                continue
            for a in range(n_):
                if abs(sp[a][0]) + rf > fw / 2 + 1e-9 or abs(sp[a][1]) + rf > fh / 2 + 1e-9:
                    bad += 1
                for b in range(a + 1, n_):
                    if math.hypot(sp[a][0] - sp[b][0], sp[a][1] - sp[b][1]) < 2 * rf - 1e-9:
                        bad += 1
    report("layout(): no overlap, on screen", bad == 0, "%d cases (7 aspects x 1-8 tori), %d failures" % (cases, bad))

    # 6. mulberry32(1): 0.6270739405881613, 0.002735721180215478, 0.5274470399599522 (the twin check's seeded rng).
    r = mulberry32(1)
    vals = [r(), r(), r()]
    report("mulberry32(1)", vals == [0.6270739405881613, 0.002735721180215478, 0.5274470399599522], " ".join(repr(v) for v in vals))

    # 7. The page's photo column: screen centre shows photo column 0.78 (td-check.mjs).
    u, v = photo_uv(0, 0, -1)
    report("VIEW_YAW puts photo column 0.78 mid-screen", abs(u - 0.78) < 0.002 and abs(v - 0.5) < 1e-12, "u %.6f, v %.6f" % (u, v))
    return 0 if ok else 1


# ================================ terminal ================================
RAMP = " .,:-~=+*vxo%#&W@"
HUD_BG, HUD_FG = (8, 8, 10), (170, 172, 178)
STATUS_ROWS = 2
MIN_W, MIN_H = 40, 16
FPS_CAP = 30
MOUSE_ON = "\x1b[?1000h\x1b[?1003h\x1b[?1006h"      # SGR reports for clicks and pointer motion (the page's pointermove)
MOUSE_OFF = "\x1b[?1003l\x1b[?1000l\x1b[?1006l"
MOUSE_RE = re.compile(r"\x1b\[<(\d+);(\d+);(\d+)([Mm])")
ESC_PREFIX_RE = re.compile(r"\x1b(\[[0-?]*[ -/]*|O)")      # a sequence cut off mid-way
CSI_RE = re.compile(r"\x1b(\[[0-?]*[ -/]*[@-~]|O.)")          # any complete CSI or SS3 key sequence
KEY_SLIDERS = {"t": "thickness", "r": "roughness", "i": "ior", "d": "dispersion"}


def to_ansi(view, frame, lines):
    r8, g8, b8 = to_bytes(view, *frame)
    PW = view.PW
    out = ["\x1b[H\x1b[48;2;%d;%d;%dm\x1b[38;2;%d;%d;%dm" % (HUD_BG + HUD_FG)]
    for s in lines:
        out.append(s + "\r\n")
    for k in range(view.rows):
        a, b = 2 * k * PW, (2 * k + 1) * PW
        last = None
        for x in range(PW):
            cell = (r8[a + x], g8[a + x], b8[a + x], r8[b + x], g8[b + x], b8[b + x])
            if cell == last:
                out.append("\u2580")
            else:
                out.append("\x1b[38;2;%d;%d;%d;48;2;%d;%d;%dm\u2580" % cell)
                last = cell
        if k < view.rows - 1:
            out.append("\r\n")
    return "".join(out)


def to_text(view, frame):
    r8, g8, b8 = to_bytes(view, *frame)
    PW, n = view.PW, len(RAMP) - 1
    rows = []
    for k in range(view.rows):
        a, b = 2 * k * PW, (2 * k + 1) * PW
        s = []
        for x in range(PW):
            m = (max(r8[a + x], g8[a + x], b8[a + x]) + max(r8[b + x], g8[b + x], b8[b + x])) / 510
            s.append(RAMP[min(n, int(m * n + 0.5))])
        rows.append("".join(s).rstrip())
    return rows


def status_lines(page, t, W, paused, fps, stride):
    gl = page.glass
    parts = ["torus drift", "Roaming" if page.motion == "roam" else "Fixed", "tori %d" % len(page.rings)]
    for k, (_lo, _hi, _st, digits) in SLIDERS.items():
        parts.append("%s %.*f" % ("IOR" if k == "ior" else k, digits, gl[k]))
    extra = "t %.1fs%s%s%s · M motion · 1-8 tori · T/t R/r I/i D/d sliders · mouse tilts · Space Q" % (
        t, " · %.0f fps" % fps if fps else "", " · half width" if stride == 2 else "", " · paused" if paused else "")
    full = " · ".join(parts)
    if len(full) <= W:
        lines = [full, extra]
    else:
        lines = [" · ".join(parts[:3]), " · ".join(parts[3:]) + " · " + extra]
    return [(" " + x)[:W].ljust(W) for x in lines]


def nudge(page, name, sign):
    """One step of the page's range input (l.118-122), clamped, snapped to the step, as Number(input.value)."""
    lo, hi, st, _digits = SLIDERS[name]
    v = page.glass[name] + sign * st
    v = min(hi, max(lo, v))
    v = lo + round((v - lo) / st) * st
    if v > hi + 1e-12:
        v -= st
    page.glass[name] = round(v, 6)


_pending, _pending_at = "", 0.0   # unfinished escape sequence carried over to later reads, and when it began
ESC_WAIT = 0.25                    # how long a cut-off sequence may wait for its end before it is dropped


def read_keys(fd):
    """Return keys pressed since the last frame (case kept), plus ("mouse", b, x, y, down) for SGR mouse events."""
    global _pending, _pending_at
    fresh = ""
    while select.select([fd], [], [], 0)[0]:
        chunk = os.read(fd, 64)
        if not chunk:
            break
        fresh += chunk.decode(errors="ignore")
    now = time.monotonic()
    carried = _pending
    data, _pending = carried + fresh, ""
    keys, i = [], 0
    while i < len(data):
        if data[i] == "\x1b":
            if data[i + 1:i + 2] in ("[", "O") and data[i + 2:i + 3] in ("A", "B", "C", "D"):
                i += 3                                   # arrow keys do nothing here
                continue
            m = MOUSE_RE.match(data, i)
            if m:
                keys.append(("mouse", int(m[1]), int(m[2]), int(m[3]), m[4] == "M"))
                i = m.end()
                continue
            if ESC_PREFIX_RE.fullmatch(data, i):   # cut off mid-sequence: wait for the rest over the next reads,
                since = _pending_at if carried and i == 0 else now
                if now - since < ESC_WAIT:          # and drop it if it never comes: never read it as Esc
                    _pending, _pending_at = data[i:], since
                break
            if data.startswith("\x1b[<", i):   # malformed mouse report: skip it, never treat it as Esc
                i += 3
                continue
            m = CSI_RE.match(data, i)          # Home, End, PageUp, F-keys, Shift+arrows...: ignore, don't quit
            if m:
                i = m.end()
                continue
            keys.append("esc")
        else:
            keys.append(data[i])
        i += 1
    return keys


def handle_key(page, k):
    """Apply one key to the page's settings; True if it quits."""
    if k in ("q", "Q", "esc"):
        return True
    if k in "12345678" and len(k) == 1:
        page.set_count(int(k))
    elif k in ("+", "="):
        page.set_count(min(COUNT_MAX, len(page.rings) + 1))
    elif k in ("-", "_"):
        page.set_count(max(COUNT_MIN, len(page.rings) - 1))
    elif k in ("m", "M"):
        page.set_motion("fixed" if page.motion == "roam" else "roam")
    elif k.lower() in KEY_SLIDERS:
        nudge(page, KEY_SLIDERS[k.lower()], 1 if k.isupper() else -1)
    return False


# ================================ main ================================
def parse_args(argv):
    ap = argparse.ArgumentParser(description="Glass tori drifting over rows of text in a photographed studio, in the terminal.")
    ap.add_argument("--at", type=float, metavar="T", help="print one plain-text frame at T seconds and exit")
    ap.add_argument("--count", type=int, default=1, metavar="N", help="tori, 1 to 8 (the page's Tori slider)")
    ap.add_argument("--motion", choices=["roam", "fixed"], default="roam", help="Roaming or Fixed (the page's Motion)")
    ap.add_argument("--text", default=TEXT_DEFAULT, help="the text behind the glass (up to 40 characters)")
    for name, (lo, hi, _st, _d) in SLIDERS.items():
        ap.add_argument("--" + name, type=float, default=GLASS[name], metavar="X", help="%s, %g to %g" % (name, lo, hi))
    ap.add_argument("--reduced-motion", action="store_true", help="as prefers-reduced-motion: tori fixed, text still")
    ap.add_argument("--seed", type=int, help="seed for the extra tori's paths (default: new each run; --at uses %d)" % SEED)
    ap.add_argument("--dump", type=int, metavar="STEPS", help="print the page logic as JSON lines for STEPS steps")
    ap.add_argument("--selftest", action="store_true", help="run the self-checks (exit 0 pass, 1 fail)")
    ap.add_argument("--selftest-control", action="store_true", help="self-checks with a broken ray-torus quartic: must exit 1")
    ap.add_argument("--bench", type=int, metavar="FRAMES", help=argparse.SUPPRESS)
    ap.add_argument("--bake", nargs=2, metavar=("HDR_B64", "PHOTO_BMP"), help=argparse.SUPPRESS)
    args = ap.parse_args(argv)
    if not COUNT_MIN <= args.count <= COUNT_MAX:
        ap.error("--count must be 1 to 8")
    for name, (lo, hi, _st, _d) in SLIDERS.items():
        if not lo <= getattr(args, name) <= hi:
            ap.error("--%s must be %g to %g" % (name, lo, hi))
    return args


def make_page(args, aspect, seed):
    pg = Page(mulberry32(seed), aspect, count=args.count, motion=args.motion, text=args.text, still=args.reduced_motion)
    for name in SLIDERS:
        pg.glass[name] = getattr(args, name)
    return pg


def scene_size():
    W, H = shutil.get_terminal_size((100, 40))
    return W, H - STATUS_ROWS


def write_safely(text):
    try:
        sys.stdout.write(text)
        sys.stdout.flush()
    except BrokenPipeError:
        devnull = os.open(os.devnull, os.O_WRONLY)
        os.dup2(devnull, sys.stdout.fileno())


def bench(frames, args):
    W, rows = scene_size()
    studio = Studio()
    env = Env(studio)
    t0 = time.perf_counter()
    view = View(W, rows, studio)
    print("view tables for %dx%d: %.0f ms" % (W, rows + STATUS_ROWS, (time.perf_counter() - t0) * 1000))
    for stride in (1, 2):
        pg = make_page(args, view.PW / view.PH, SEED if args.seed is None else args.seed)
        for _ in range(int(8 / (1 / 30))):
            pg.step(1 / 30)
        tim = {"sim": 0.0, "backdrop": 0.0, "trace": 0.0, "shade": 0.0, "edges": 0.0, "encode": 0.0}
        t0 = time.perf_counter()
        glass_px = 0
        for _ in range(frames):
            a = time.perf_counter()
            pg.step(1 / 30)
            b = time.perf_counter()
            back = backdrop(view, pg)
            c = time.perf_counter()
            hits = trace_rings(view, pg, stride)
            d = time.perf_counter()
            glass = shade_glass(view, pg, env, hits, back, stride)
            e = time.perf_counter()
            edges = antialias(view, pg, hits, glass, stride)
            if stride == 2:
                widen(view, glass, edges)
            f = time.perf_counter()
            to_ansi(view, (back, glass, edges), status_lines(pg, 8, W, False, 0, stride))
            g = time.perf_counter()
            glass_px += len(hits)
            for k, v in zip(tim, (b - a, c - b, d - c, e - d, f - e, g - f)):
                tim[k] += v
        total = time.perf_counter() - t0
        print("%dx%d %s %d tori stride %d: %.1f fps (%s ms per frame; %d traced glass pixels a frame)" % (
            W, rows + STATUS_ROWS, pg.motion, len(pg.rings), stride, frames / total,
            ", ".join("%s %.1f" % (k, v / frames * 1000) for k, v in tim.items()), glass_px // frames))


def main():
    args = parse_args(sys.argv[1:])
    global CONTROL_QUARTIC
    if args.selftest or args.selftest_control:
        if args.selftest_control:
            CONTROL_QUARTIC = True
            print("control run: the ray-torus quartic's t^1 term has its sign flipped, the checks must fail")
        sys.exit(selftest())
    if args.bake:
        write_safely(bake(*args.bake) + "\n")
        return
    if args.dump is not None:
        write_safely("\n".join(dump(args.dump)) + "\n")
        return
    if args.bench:
        bench(args.bench, args)
        return

    if args.at is not None:
        W, rows = scene_size()
        if W < MIN_W or rows < MIN_H - STATUS_ROWS:
            print("Make the terminal at least %dx%d." % (MIN_W, MIN_H))
            return
        studio = Studio()
        view = View(W, rows, studio)
        pg = make_page(args, view.PW / view.PH, SEED if args.seed is None else args.seed)
        t = 0.0
        while t + 1e-9 < args.at:
            dt = min(1 / 30, args.at - t)
            pg.step(dt)
            t += dt
        frame = render(view, pg, Env(studio), 1)
        text = [s.rstrip() for s in status_lines(pg, t, W, False, 0, 1)] + to_text(view, frame)
        write_safely("\n".join(text) + "\n")
        return

    # Everything is built before the terminal changes, so nothing here can strand it.
    studio = Studio()
    env = Env(studio)
    W0, rows0 = scene_size()
    seed = args.seed if args.seed is not None else int(time.time() * 1000) & M32
    pg = make_page(args, (W0 / (max(1, rows0) * 2)) if rows0 > 0 else 1.0, seed)
    out = sys.stdout
    fd = sys.stdin.fileno()
    old = None
    if termios and sys.stdin.isatty():
        old = termios.tcgetattr(fd)

    def enter():
        if old:
            tty.setcbreak(fd)
        out.write("\x1b[?1049h\x1b[?25l\x1b[48;2;%d;%d;%dm\x1b[2J" % HUD_BG + (MOUSE_ON if old else ""))
        out.flush()

    def leave():
        if old:
            termios.tcsetattr(fd, termios.TCSADRAIN, old)
        out.write((MOUSE_OFF if old else "") + "\x1b[0m\x1b[2J\x1b[?25h\x1b[?1049l")
        out.flush()

    redraw, suspend = [False], [False]

    def on_suspend(signum, frame):            # Ctrl+Z: only note it; the loop suspends between frames
        suspend[0] = True

    def do_suspend():                         # give the shell a clean terminal, take it back on fg
        suspend[0] = False
        leave()
        signal.signal(signal.SIGTSTP, signal.SIG_DFL)
        os.kill(os.getpid(), signal.SIGTSTP)  # stops here until the shell resumes us
        signal.signal(signal.SIGTSTP, on_suspend)
        enter()
        redraw[0] = True

    if old and hasattr(signal, "SIGTSTP"):
        signal.signal(signal.SIGTSTP, on_suspend)
    enter()
    view, size, paused, stride = None, None, False, 1
    fps, slow, quick, frames, acc, t = 0.0, 0, 0, 0, 0.0, 0.0
    last = time.monotonic()
    try:
        while True:
            if suspend[0]:
                do_suspend()
            now = time.monotonic()
            dt, last = now - last, now
            W, rows = scene_size()
            if (W, rows) != size or redraw[0]:
                size, redraw[0] = (W, rows), False
                out.write("\x1b[0m\x1b[48;2;%d;%d;%dm\x1b[2J" % HUD_BG)
                view = View(W, rows, studio) if W >= MIN_W and rows >= MIN_H - STATUS_ROWS else None
                if view:
                    pg.resize(view.PW / view.PH)       # the page's window resize handler
                last = time.monotonic()                # building the tables is not scene time
            for k in read_keys(fd) if old else []:
                if isinstance(k, tuple):
                    _, b, x, y, down = k
                    r = y - 1 - STATUS_ROWS
                    # any press or pointer motion (not the wheel) moves the tilt target, as the page's pointermove
                    if view and not b & 64 and (down or b & 32):
                        pg.tilt_target = [min(1.0, max(0.0, (x - 0.5) / W)) - 0.5,
                                          min(1.0, max(0.0, (max(0, r) + 0.5) / max(1, rows))) - 0.5]
                    continue
                if k == " ":
                    paused = not paused
                elif handle_key(pg, k):
                    return
            if not view:
                out.write("\x1b[H\x1b[38;2;255;255;255mMake the terminal at least %dx%d." % (MIN_W, MIN_H))
                out.flush()
                time.sleep(0.3)
                continue
            if not paused:
                pg.step(dt)
                t += min(dt, 0.05)
            frame = render(view, pg, env, stride)
            out.write(to_ansi(view, frame, status_lines(pg, t, W, paused, fps, stride)))
            out.flush()
            spent = time.monotonic() - now
            frames += 1
            acc += max(spent, 1 / FPS_CAP)
            if acc >= 0.5:
                fps, frames, acc = frames / acc, 0, 0.0
                # Below 12 fps the glass is traced at half width; above 22 it goes back (as stormsea.py).
                slow = slow + 1 if fps < 12 else 0
                quick = quick + 1 if fps > 22 else 0
                if stride == 1 and slow >= 2:
                    stride, slow = 2, 0
                elif stride == 2 and quick >= 4:
                    stride, quick = 1, 0
            time.sleep(max(0.0, 1 / FPS_CAP - spent))
    except KeyboardInterrupt:
        pass
    finally:
        if old and hasattr(signal, "SIGTSTP"):
            signal.signal(signal.SIGTSTP, signal.SIG_DFL)
        leave()


STUDIO_DATA = """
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
je7vBB5ZUFeGPzqVWlrQuTeLTrhwTCQR/xXq4GC4UfEoycXuDkWWKkhROaS75Nd/xfyPn3t3RdkYbnNDeohaAMTqTxWFLse3I5I/GLQ474niIP5xNARB
1CT1OW/w7YiihPMFbLADSxvWwcFmWtQam32BTDmcTwEHJ5vLQpAmycRdId3tkBqqg2fuWEk4GSFVK2M1Q1SumhYOw0T/X3VVhhOOxxN1bb9PoZrv6if6
FL4GcF3Llq9YvHixadmpVA6+r7H2ZEp8EfjDF4QqFwD/E5OyX82RqmfOK3fW+Pg/NfOfKyEIWlhVqWKVh0K6Mq/Rl0whYc+uwPqg+fCXqrJFVdB+CvGx
AH0ZHkhDff2SxYs7OqYx/NcB/2dO6wCfRCqK/VP/V5noHIk9sn+uXLV6a9/Lu46fOvnuvh2b169ZvXrNxi07dm7ftmXD22+9ter1la+tfH3VG2vXb9yy
s2vX9m3b4QebNm7avHHdmjffWL169Rtvrlm7buPWnXsOHNj7zpa3V7782uq3N2zfd/Tdgzteurz97TVr1mw62vvs+sOfnj956J1Nb69Zu3ln1569Bw7s
2bl9y8Z1b7/91ptvrVm7du26DRs3boKvzZs3b92xE762w6fA14b169atW79ly9btu/cfPrxv55aNGzZu3b6z69Dx97pW/eHSoTWvvb7aeOQF68BjX557
dstOeMctB4+888YLTz396qY9+w7seWf7jl1bN2/asm33rm07tsLfNm7auHnL5i079u7dvXX7tm379h04cnT/gZ1vv/rqyjU7jhw7uHXjlnfeP7n1ia/c
tVef/dPOLW9uTL7/+NPnX/ji48d3HDuyb+e2nUc/2Lv+ledfXLlux/6DB/bt2rl50/r1sADbt72zHd5/w7qNmzZs2LAZLn3dhrfh5tZv2rZ1x8ZVLz3z
1HOvbujau23T2xt3HzqwOnXhka3fPvLdU/tXHf394xvOvL/t4qmXf//mmpXrD+5ev/qtPWc/3LX6uWdWbtq3e1fXnp2b12/ZsWXT9q27tsK7w/9gPbZu
27Zj+7Yde/cf2L/11RdX7zj0wdH9L/5+z2c/fPH5iTXbNzyz488DB1977LXPN125+trY6Y82Xrpy+PnXNpw5deLMx3u2vb3r5PF96197Ze3OfQe6YLG3
bt20ecvWTfA0Vr3+5qpV8ETXbVy/Yd26tfC4tm/f8sbzf16z5/2TO1984rGXdmx7c932tx996UTPmezWnvG+zNYnHn11/xsXXkms2/zm6rVvdm1/cuXx
XV2vrDuwY/fGHZveXL3qrS279+5Y99ZrL7266o3Vq9544603V61+c/Uba+EhHtyx/u11G3Z0bV277s2X93/8RvLFTbve61q/Mp0cevPghS8nrwye3Jh4
7Kt1zybWfbn10KrXtqxde2D9S6v3de1YvXbj22+98fRjjz3zwuo1b7+9ZvWLzz71BHw9/vhjjz7+5FNPPv3nl1a+uWbNGytfeO6JRx57fuXat9dvXN91
csvzr+7auOqNla9s35tOnD9x+pvHtm06f7Dr7KHP3z2Y6Dr0xsvbu1bt6tq2fd+x/Vt2f3gMduG6HZs2bNqwfv2mLRu37uja09W1by/89862rfC/Hds2
7d63Z8vzGw7t33rsxM4tB9/d/86Od698seMvW5/5Y+7M2a+OHUl9M/DU6UeMi09fzT//0cuv7NoMS73zhScf/UP+kVc2bduw6hljvO/C+11vPbfp2ImT
h/eeu3rls6OHPv3q4yPw3pt3H3z3m4T71KsbdnZt2npwzZ6XTp058fKqla+utNdu+m77ocMHj24/dXjX8Pdv7blwdmLL3mc3du18Z++hg7v3vnuia++H
+3Z8cGz38SMffPrGlg1wLtZv37VnNxyBrTu79h7ev2P92vXrt27fsnXNnr3HT+/e/+E7O0/s27b33X3btu3a/cbRV+1Tj+z8+ujIHze9M5ha/7X95Fef
fLjqL3tf2Lx5y4uPX8m8vnvN4+Nf7dp5rnfoj8+mJp9+8Y9PG5knnnzcefSZZx4zn/7LU79/5KknH3+0MJI0u7+++vGB3ZtPTj7x1oFda7+zDx15Z93r
z73VveWxwoEd55LPnTn39clzY+cf//SlPXt279zz7pG9e48d33/o3WOHj5w8+P4HB84dOHX8wBub9h/s2vT6Sy+tfO31lStffW3V2zvgbK9/9Y3XTn2w
f9/pXaeOHvzw4KEDcBp3Hdy7bef+A9v3Pnv23Oufj3+e/vIPZ0c+MS/+4dSf9r+2eeNbT/Y+vvmVzMcbP71gPTv6p9cef+Vp86VX//zyq6+9+Kj92O//
8PifHvn9o0/DNnru2af++OKLzz/7yONPFp56NPfY8OXBg2vfG31u+8uT7jN/eeHZF/7y3JuPb+o++uXF3+/ueuq7a5+sPLzxwIn3Pzhx4t33Dx/+4Mjx
M/vP7j915IP33//w+PED727c+V7vgYlPrw0eLuxMffjlxK7vus4cPrbjvT1HDx089/4n+947uPfUrhNHdx3a07Vn1+6D7+zYsX3NO5+/P/l1sn/tqo+f
7HPeffP4ri1b3Eur3rryxravnrD/8sjzrzz15lOvvfzndU//6eUXVz/zl+cfe+SZRx957pknnnr+2cef/OOjT778+OPPPvPKk39+6bE///7ZZzJPDT9h
fnPslcur3ykcfKuw85Guwuod7umPB/605dwjhw8/c3Ldmn1vrz301o7T7x07feLds4c+OXju0PmuIzv2b9y19Z19a786mvrqxGOnzz+y74fMwbGL7xeO
f3bu84+OvLfvnUN74SCfOH7g0M6jXfv2vLNz7/E1h46sO7nqkVx6z97RC0cufbA58Uji2SMvbTjxlzWXXvngwp/6n3nirSee+fPzK594/cnVj6989fnn
nnn5sedfePzpP/3huT8//vTzTz/xzBOPPvXYEy89/ecnnn/yLy/95cWnX/vDc0+88ofHnrTPvHVw5YYvH12598/frnvs0ivPX1z56Lmdj2zd/8arWzZt
2LZu77rVW9bv3HPo5Kljh9/Zs2n7OxsOb95ydN+6rvUDZy7mPjsznD97PH/13YsT57/6+vP3vu0+cvLs7hO7j+zs2n1w/7vHDx364NDxo5s/fPfoof0n
9648ffiNp853DWzoenvlqZ0vPN73et9reyfMR/8I1/XCX1585qWnXv/T/0vVe3Cn2mVpYr/Iv8D/wOPl0MuzuqfHPeNyV3VX+uLNii8555xzzjkjohAZ
BEIEISRAGQmU45V8Dvqq3LOlC1cIwbP3fnY6nANclIDHptJQJBpZwL5l4DCMNxIVYdEIDCIa90phsEk0LJPER/NxXBQX4WBxKKQiqwuRutguMqzL2KmU
7sXuiCiVQptRJgU52KRR2IzGhNlnNHqsLrvD43BGTNaoVa+djmq13bu7QXp8fLMzQGrF7eNishbLJuNra/lCMbpWDhXivlTSFwgF1hJeTTflRnvMayYy
WRdyS6jMAVevbxJumGxETKSSuDScGM2ikFkUCpEO4DEYeAr68e7x6Ra5R1DPMLPiUGg8lY5mYpgkFpsgoDPpdBKKc05AInIKtaQOWvlcV95lZXOMhrDC
BYqFBhRsrVWhjydD0XAi7rW7/L6gM+i2J+z2RLp/eHp7gkY9Ho6vT5/OSmcHmY1WKJsMg4hJ7o6PDg73Gkl3PGpzh+J+Tzjus4dl6nVNxmhiG4Q6tSJB
FZqPcbc8DJGLsNkIi4lmksksAoVEImEoFBaJhMXhJ7e36Bv4yS239y8EFJH6hkeTaM8kCppNxnIJaAGOwntko67IJeHr5aXQ4EjYg1aDWKQRG3wmm1Fl
NJnkanU47A2FUtFYKrEBbOmJ+AAlshvZrc0wKJrRSCyRLOTC33Hfn1CzXjOZjMQj3d3jo4Oj8f5Ju1eKhPzxSMDtNwYDsbggKNIIDCqpVCyJEXS2ySOB
hKLTKBgWEbAENWc5iYB+IxDxz6gnIoZ2hbsl3hOfSQgJQd8/oYgkBIUikHB4BplMoTNIbCaVxqBjaVNiR3q9wZRqtTrQrtFoeFtkLQZMFon5w9aANRCN
xKOJbCFX3KiEM5nN7a1ut9vuDuoumyeeSMeCwVyRQKWzOGw6jYh+mO6fn5/MJmfj0XC0e7iftcfdUZvGZVYbbCIrXUnk8sQSyd1j1DCZkR7oJCaWQEYR
MFTKGwpHRNBY9CMGeb3Do/GANTfD8ezs4uzqHnnFogjPL0QiBoPHv6DxeDSRTsSTQDrik9lPrEdyhfvooNHoUiZTQyXTPdlEPJ0IbqSKa1an2xkPhbPl
YqlUXo+61zb7O+12Z/f0/GIvHvXZHU5veC3xRqTT2RIBjUbBE9vt85vp7Hxyejza77ZKkXIyDZygM9oMYoWbTSdwhVo2J7hH252REQaah+cgmDuABYt+
xrxgXh8vMN+fLlFv3x/O72+wJzffZ8jl95vL2QXqFf94h8Vj3wh4HBb1HU8iUwgkGp1BxrPwtBneZ2g+gRohlOkJdJPFGwkHIonkut/ptNtd3mAsk81m
0+loLJOMN87OjsYTQElUJpJdL1cL6+mogslmC0RcJoM8aFTLG/Fqb3Y/O+5UaqWNdCKfjIVtVrNWq+HarByKyshgo04E5SvsPfEBJJA71OsbCvP9FblF
Lp7vzx+vZtPni4ura9T97K4/PN4/Gh1dnSPI490Uhb5+IeAe8CgMFUN+IxIoRAyIFVAbHlCjbXw8JBLjqRqdyCeOe6yOYCyRi/qdoHgGg35f9KQRX18v
1vKZbKZ5PZ1e370+7PS8wUA4nAiHum8IkcmicXj83d3+ZiVXyBfX7642CuupVC5fioXSLr9Hb9LKI9KgUxg2KFzJvObk9gY/e0FOv788IM+Pz4/XN3cA
9OnkdHx9d3D7cH8zuXi+Gp6dnj0/3j2dgFzxgn14wiH3GPQzGsEQSXjUG8COQ5CHCebtFDNLY2wUvp1u1oHOwCB3gq+QYz0QCPvD8XDy8BWUiq2NfC5f
rdc7u+VCqVCpNasbmY1isVTZOLg8O7m4f7l/Prw9boHw2Gnf4tBPT8NEtpgrrif3R6FoJuJa0zudyaR8Qx7ntnXt8S1y+fJ6+PR6h3p7vn64vLg435+M
T87Gs8nB+clocHB2Nur3at3+cHS0f3p2ejoc3j+cP75OUWAUnzy/oVAvFw+309vpE+rqGrm8OWVLEFVI4tAlxG6jW2tU69X17d3hdiu/1n5FYwhkCgPd
a7R2dwfjcX+z39obj8/OdvrtZrM5uH25u8dcPdzdXB/tjXd3ew8MOpmIQxOmxfVms1rJ50aZaDDuXQta7Amdz+yk7ttuCRgUFrl/uL6eXl8COTg4PBmP
dvd6R/v9UW+339sZHhyfjJv1zV5/tzc6ODmZnu0OJ4fDm7Obye3s+vD6eHp8eHx2fH7+gn8+fng4ya2KAmq33BRVGLxmvdVsKLc73b2DyVWp8YjFkYg0
OuriaHoyOZvcPl+cI684CS2y80DlcZn4kbNMQ9AoDAq5fZ5Mb/FsJovFImJRd7t7o9Fms7CRiIa9Ea87B1pqlzzqPAv3EDQei7wBM17eX07Pzk8u9456
B512pVPcadf7rVa3Vdvq7h5sbW0P9gY7vc7+2eleb3JwcD443T3bOd7drW92ep3xaHJycDi9no0vXydkMtka5Iq16kwmE8n4yzs7uydX0/OU2xfcuCES
7g8Go/Nb5Pn5TWcQ7NLNiQKUYqlcKVeq1Q0no0Y5YWLwODwei396o9Go+J1WIdY72KoDjmXi4fBazhXPb1Z8Hk9Je0XEoV6QZxTq/uX28Xq2Ozru7HRb
7TIgTKlRzTXr1a2dRnOzmStXa1vN1nZvbzDYH+309jrD3kGzv1ksbtSr6+B3nb3R7vj06ubm5tw7PhRLyTQ8x2qx2xxeDlPnOG+PfAC+P5Cc3ZxdXD/c
vxUI+1LYHpTKUCq1+ua7NDbrQAJE2zmXxSThvt8Tn3bbtXwksnVYAC26vLzVrqXC5pTfGFPjEcnexdMqsrK6sgTfgvd8NtnfbW02S+VGvgLzdK3ebNZA
pNVrhRx8jtZ2o9XttRrNrWajXNmoZKLZZDIbS2dA/DX7g72jE+D1q8pAKsQTrFZ/prB/ury0vIpO2Xud7eJawF+ojF/f0CSXXpDeKAJz14DU640GeMSt
1vZ2u70NLjqdTrfb6zmySTkLfbU/vt5tlPKNnbxcImSx1CGbEHvePGzXG5UEwSuTmOL13fPFhZWV1av7w8nBuNfarjTTuVy6kMxni/Xi3LfVHMh6IEcU
G1v1eqtQyOdLmWTI4XB7/A6XJxxLpoq1dnO7t7u/12/Ytr/1ojYwe2pMZttGzOm0eYqt7db2cL/YvqBiXrHTaGajBMyyCWK2CaDDX4IY6fV2gPR29/b2
R2P4FuZ9YZWEXA33ukMEfXl+4KKjUecTEEAskaVe8qey5K1lAmFlr2CVKb3bi0tLX76NdgCDBu1cIZddT6fWkmvJDVBw1oE2a7ncei5fyJerJVBoYmtg
xtboNUqx0Wb1eOORbBEaslLKg/aW41zqz8gGhUmlMdi6F7cI0k1X272j5vq4echH6NFUrlCpN7ZawOK/mRsavN8HOWlvOD44Ojo9m5xPp9OLsyOLLv90
tL3efDku2TlstbdQTscsAadl1AvXQ4vbBCqVxuYIRBziT17x5g/fvn3ZG385O+kVc4m1SCwYi4TW1mLr+Vw2G8lm0unMBtChnMskIwFARYlQIhSIRAqH
17+Wylcr66mgUsSPVLbqH7AKicncLK1lU08IiYKNBQLRjUIl2T5I0d3hxHqxsrnVagODA+wd0EUAHbq9nd1dgB6ksvOL2eX1NYik66vp6Th0/7ifMevU
6WTQ2OjUq0WvJ+ry5nfiOd/mIpHG5bDFUjDuh4Kepulf//AFWfr66WTYy67FQgFwY9gfTSQiKZBIEtl0Mp3MrGfWc+l0OKgRCTmgbWNyRTKtPZWrb/e3
I0ZzY2n52/FpG39mkTsSo9v7m4ErWT26ayZjyfpWbpdXkutc4cRGudbc7nZ3el0Afbu1BbgPtOnu9Pf2xyCELmZXN3cPjw/3d7dX0+N+fOPo4GrlMW7W
m5zljFNvyKwnkt6gUcmsr7B4HJFMbvH+v//+wy8fUZ/+6kL/9Rtx6cOw20jHQwG/1+f1+L3eaAT0vtFoOBKPrwEdEiCJmZQiDp1MJlFoLIkx3vq0gv7y
l2WuUitk4NGLn/UZm84cBNa8KPu9IZxAIkUVdk5H1iqc0EPJfLUBadPtbDdB3DZh+Da34C29/v4BSAGz61v48ZFPj/fXAH9Vd+I/inu8iWAs5OJwqTgw
UzrNcil72f2NKFCbHZHf/fkTiqW1OVUaPv6bb+XnlS+DXrMQCfpcbqfD6kucB0ygjJqMFoPLG46AJtCjkQo4bAaZSMQS2JrwT6xo0e8r/vjzj401LZ9O
Xq0GDFYMHkvB6U4fXrtHCINQrO6m6WOlUqE0+ZP5WqMFLb/dhAdc6vUqyEMgmEGN6fT3x6eTi0vggHvggdurs+FWLqBrXsdryfh20GtQoL99Iy8RCJ+4
EjlTSCRqDO7f/fkzXvxPf8HQBGzsx9//s2T5//74x48/dRobIY/TikHQL3wBmoBsFErlfKXcq7ZOEAqNyaQzqGQCHk9gKJO/CPdSB6ZL/cVnEepjxiwk
LCZ5FEq5Vmv8ukATyQh4qlBjiQoWyGodGMRMrmi2VAUWb9Rr1XI+kwBBFvD7/SHg3vR6udkbH4IIAAFwC9hzNmwXI2al+HWk0juMcq1BZdDrtBKlWKjV
2Jc4Irnrv/3+r1+puj/IOXiSaiLexsk//DP3rwx9sLXuC3jtJpFQKoOLnbJd0P4c7u+D4jXcOx+WE+UTFAqNwVIkwQ+CMS14Ne7JOrdPdVuaJOYuf/sj
ekvLcDH72o0lEo6uj+vozFqXKFLrjGazwxdJA2uAjngt7Pe4XUCcLpfb6/P5g5FYKpuvbPXHIArOz45HO/V1v4aD2cDN8kEXl4ufdetJHXb505flRYGC
J/3nP2P/t3/5mfAPP2fomisSfuVyJ0YWrP+J8e+Cf6UojRqzQa1QySRcJpNBm4wG++OTw9FoNMVSKCTMdSMQbH3BsR2/SHAp6+v+ztiBHRQ8/AMMiQhq
Fp2bSyTS0c1Pvzr/4HZlivyvyoXVS5FcpdMbLU5vwA/Q+oHZQYC5/4bfHwhF19Lr+WK5Wq03QXpqVbNBE3vnynzcjm7iwnIJ5k85GxW3vEgu+6hSJ4/x
L0TUf/qnD/8rQ5qTFsfbdzgei7RENy7+48I/YX/gCDUSARU1OxzstLfbR/uApvXNanVzq3d4+QgmL9Tql07lJ2UGzP36F+x5UK07GRVMW7SxI+52OaNh
BkNh82f+jWY1+oTOAc8uwDeTFCZPJAFJV6qxeoIgksKhIEgScx9A/MFwPAkqOagNzeZmJb8W8hiZWyn/0scVkrD1y7cfEvs1ijmQrY0+9nZ+/fDrT81S
QsPD/YmqRTEoJL0djKCFQsOwLvuZ/WcF+q+2b0TkfA9m3GI+d7+ZzaTSiWQisZbJ5jZy5c7B+dlXrKLAwCsd62nE/TwNMCm39ZPDG0ZWxSdRqGqdgfNf
fzKpLjSla7rK4vidqEhc5lKPcGg8W23zg5KdTiXi0XAQKuD2eObmT6RyRWCiDqgMzUrKrcDhDIs8Z/0Ug6c2yLVe7/zs7HS4//G43el/+vrxp7/++Jc/
/Tmn0fPodKEkUc03IwpjdcD8l3/4bML+kGRkiq1yKhqCi1+uEGi+Qj6v1+MLhELRFGh7Cq2PtCjSxDk6e9cx3LbLyj5sBt3Ps8dNpVwiUziN1qpi+wFF
ZArkWrs/4zY49T9/WtCeIVS5M5IpgK6tmMuk4jB6weN6wXwG2V+sNtr94cHhwV6nFNaRuJeJQHV5EsYI6CoWmwLmptlht1HLpsoflhY+fPj6CbhBMOSo
JzyVbT1aiDvPWPLcwj9+/Qf0n2O8RavFZdUr5AqNRmcCkWcxK+UKg8kMZsLo2ka+uUCPJ1WSwM02aXZRqIVI54HH4wvBBs2iksu1/135pXF4hRAZAoXe
7l+rNL2BuKb4bf0CJ7AnS80OKF7NahGMtTFgGiDBUCSeyILS0Nk7OJ1eXV0cdXMu7q5d+mcr7mtskUzHtkQsMg65Ox9tl1NB9+7yytfPi1+/fv1EWRfI
iKw1fTQV8gnFn+P4/f/28f9C/tVN+ZiQbRq9kVgkFkv4wXyqkYpEDBKZylYE0vn0RqOJo0pYnv6u/nD30JRRsVqivoErPRmvi0SfP1FkjL2rVzxDINfb
A2v5TikRk7Kx8sEy05zrjk4m56dHw26zWshCFwRDoUg0DnNPs7N3PL17fkPeHi92snrMWrW2sMzki2UK8YVSyKLgVu8me61CwjbEErAo1OrSyufPCx/H
fI5C5dL57SzKeIEhQ//wvy+4pNTFccMBWsX0WjQa93j8btAs0egMjlipy+wPUjrxZ7mfnUpo8cNY8WB27Hj1zdi2Y0NiSJV9FEhsMtvkO44O4DuCyWJz
vNX4KRFZi3zBq9cPFpZXkdXlhYvD3e16CfSGsWgstpZMrReA9QcnV48IBk8g4FDX/Zho8kxfVehMDq9XlTUqBEwSZuX6eHczH5mRmVwWg4jGfNH4R/FF
dp+l05rpOuJYYpGY//HL73/HIX2opxw6mUirV0hVIjaFzXzcrpYqW2cYe9TL/VUWD9ZcI6NRgaonB8OzkvCIoTT6mEKjS6bUWuwWVe4eQ+HJdDb/WnFr
cC1i4bZ++qGPcKMHCJ5EpZBwyNLseK+9Wd7IgHBKprMgdAF5jmZPCJZMZ7KYVOztloMq96rsvshGp7AUdmilPDoB/TQdd6qZOwZXxOfSiYRfSMT1VOkc
y1nlI0R0vSqQuv7LX//tCw+DqcTEhKVSizdEkGjEoJQIDAaJ7VY+xguPTer8rz8TPy4eiHGE/YQ/nw9Zn7SlVtZI1lplEoVKb/HYpxgaX653BVOFrcEx
bZoukP9S+kyx7ONYfJFEyGUQMctXp/udRqWwsb6+ni+U4BR3dHGP4ChsgUQuE7Hxs4LhO4j2VPXCljDshKxqCYjh1ZuzQbOOFUpkMgmPTV8+EH9oGBPL
mJMdWnUjXVor/P5nBY6MyiWYuEK+sPxxmaLGOEVqr4ksoelxPjX2fLryreVtoNiyLKZy0JWyuEIB7obtWR8mmcpY1StRaK0OCa9P4Ui1Vl+ytD2+RB1R
QqLo5+aqtIQVKA1Wi14pAlxYvgK97latAibbcrUOBu3Di5tXLIUtUurNFr2Ciz1YU3rSle3D7yosn5ANWLUSDhWH3Bz3eySpTKWQ8tl0KiqUs3VlvrWC
3YtnOwrrrh/aBd7nxahMvlj//GWbbNPlN4ij3sqRzihI2PwKuYHGIy39skyWGj6pmTI3BzWpbCj2uK5+ksv3871cDl8ACjfzgC5UWXxrxc7B9IXYt7SU
6qVfiO4vfJ0NDBYes0rAJKKWpsfDbgu0QrXNxlZnMD67foIZV2m0e31ui4Lx2HAlKo3dc0OCiw7lIy6jXMAiYV+vT4/oAL9cymUzKOTVbzI25YiPG3zh
WXJM1l/7+8djscHHX/n2FxT+Eze+tUuU5IwySj5qPNRLJJrwMZu9/BNKYHQ2sGW+EF128k7WT1ijlE3Lfz1b/vzTj39IB9V0Fldh9qdK3aOrZzR1O732
q4a4IKiS9Y5IvrQR95rkfBoe5PPTUb+7DWaxdncwPpk9IFgqV2ZwBGJrUZ9JhDtKlsHtt8weCbtWXPNaNRIujYB6vLjhqTV6tVzIYZAJuC9RJtPsG+Ro
S/3AHanUbO9sf+Da+ctff8JLBWurbH0nkSwlhUJ57YJFI3n9SHJAFzCVZkveQ2yd7SI7RbLrOm0zuLl8qob5F3/4S6yTtJrEBm+q2j0CjCAx6ZkvDQOP
EvkssvrWm616JuTQSNhk7Or95enBcLALZsf9w9Pp7QuKwBAoLd54JpeOuZXU21pvfDa5x1BpWH81HXIZFEImGfd28yo26E1akFZYVAJqoDxZIRC05IqI
vJrPpbOFcsmrlDFXlpZN+RGiCI7RJHLHGNJiLojljZ6V+Eygpr9w5UZrqHBo6euPLVWJWk2TmjS6Uf4z5ef4n1MIeicTUYHha+foChCaxSfGijmrjJ1F
ZNZgsd1t5KJuA3AAAf1yNz09HA+HYGQ/vbi6/44mMoVKq29tfWN9zadjvfWGZ7Ob+xcU6s3VzMd8Fo2UCxA/YJQWi9WgBgSiU4nfaH/h1j8rbM5mwOH2
eYPxdN5CYRNRi2jvCdVcnBEMiTT6yiF3GiWuDFrPoWMxD0tis8vtxlRJG4PM1gWNfSW1EvU5OeYD9dO/G4h8wefGviVRG5xef8eS2UIZxRXwm9TCPlFm
DhZbrfp61G1SiVgULPJyN5ucHB8dn5yeX94+vQL8fIXZE0uvZ+I+HQc9PJrePt/OLmdTU6eSCjuNSgGTjHkhqh1Oh1krE3BZTBqW4wxlf1wkL31Fo5ZQ
Bps3nPEvM+jfvlFKRFttRhBUTm8C4Qu+jvmGjqotLAr+FrMjsXnBWF6+dToYEjOLqgqJqCTLKuoD9YsOL9dqv25N/NX96f0rhgw6IA3darcaVbZfKSKt
L1utlVJhl1El4dAIGOTp9nI6mUzOz2fX9y8ImkjnyvSA/4l4yAV6/8Pjy7uHm+ODo1Ndv7mx5rNqpVwa7o1iAG2rzaAQcNksJknEkxvXmofNxbspekum
NTvDhY8swoqaKbxKPQk1wQvs28aBYi2vebudJqVMKm5rvcSzOn2xjdIhxXXgwiP0PZHo+yKy7EjRMEOa2qj7sDlJ9afPKAyRwZOqjQyNViuV2D5SODJH
fH0jEws4DGoJj0HCoV6f7q5m0+l0dnX78B3BEKhskdrk9IcCHquCiT48ury5mQ139w5U++1yJuQ0KvgMAopuAl2f06wGgyyHTRMSKCx9bDN1QiARTvgy
MOgt/coj6rYZSELB9IyfgAl3WhipRvnYpz/LmST0Rfy85zZ74/ntCUJ5OGc1p8NIq3m4tILexiPbqyyJZHvjqTp5QeNJdK5YZbDSBRIRn8No4kg8nTcW
jwZcFp1SwmdRgANeHm/hJ7Bc39w/Afx4KuxYzU6X06oT01DHZ9fXs9NBZ3esOOxvFuI+q0bMIaNZNtD2ua06hUTA57JEVDSGZ16zDlBo7AGDByrb6s9C
lLV6qEkKdRUMgSWSnV3wnF7ZVS6xwiYil9s8ilyosYcL7UsMjSdRWd2BSL53uIzGf8B9C/cWsIRCmNh+wBCpdA4oRjYXUSBgM2i57SU0XW4BMeayGjVy
MZ9FJWJRby+P97e3t3d3D8+vCAZHonHEco3BaNTKeaTXw9PLq+nJoNUfiSajdjUDUhCIexTfCYYfD8AvFfK5TAGBy1OY0t4hiPQtEpMvFK2U5csSQ4ab
EOsGOBpfIjkdMcxuySxucSFrBqkxd3jFkhrcydrBIp4p1rjDiVRxsLyKIX5e+aiJtz4tpDyC4RuBxmIDY1pcfppAyKUQip+/LJNFOqt9vktKIeGzaSQc
GgEKzN/q7unlDYXBEUG6kig0Wo1CzMI/jY7Op+fHg05vyL066YMU5DWD0o0ROEORsNdmUElFoAZzEusVTTDn2D46nRVe+o0ZdyGk+JafUeRr6hcui86i
sSeVF65I+JShrfPMER9OuTPGsRlkT7YzWcHSFRZvIt87m61gST8jv/LNa9vjiN00QQMkQpkGkDlMF3DpWMT3+XyJJFCbrFaL2aBVSkEXRCZg0cADz89P
8LMQkTl+BlcoVShBd0DHPgwPzsAkv9/tD0X3F6NuJR2ya6VsvNAVjkW8dpADhHwmjWrRSAYqjyDX7u57K7GDzXYloNSWMj3hJmmAKSkVcvLgVugF7ew1
ryUkiqia9axnuvB/fuIYU8PTQwpTYY6DVD9bwZF/IHyTCIObO2Gb7RxD4QikSpDPQnE2F2Q9nLX3dUrkKQxwu5tRPycQjYTHYlDI2/yNft4QNMTP5MLm
TCrkUDB3+3snpyfHw/5gKH6+Otlr5mJuEMEUgD8eA/jVMiGPQSWJGTS8Dr1jKVa3RFuSW48Ql5d3ZQPHyb2B8b2Ya+OOWIVLGpd9Mg0OVqlMxjgYNH39
9z/8z2ilKXi4d4uX60FVHbJyQ8efWISiwl9qxOypOzydJ5KqjHZPKMqgU/AIGj0aXhFAV2cC2dRi1CmlIi54cgIOg0Yhc0FhsKC5ZnIFYolExGOS0bfD
7vjo+Gi4uz/ivVyfjVqldMCqFjFE7tha3Gc3aWRCLp2K5+EQjPp67TK+HlzTE2xqlixEPGarkKt+LUjEbOI0hXKYojJRDxG6ss7yGLboG+KT/+kTenhc
W4uMLhGByhKvDurGuP1P9M9+qbdQXXNuvhBYApnKYPeGEhkO6Hu/ugrb3QU8S6LWW+b4VTKQgejvCqBRqPmKEo5ApjI4PKFICHhNRN0dNHdH4/F+f38k
xXy/new1CjG3QcqSeuLxqM9mUkuBCym4phWPxoXMYa2d3hv60taMLm8a4/cI7WQNVaE5tMg5yk6UGyitzAq6pLcGpLVteus/L/xOKhUfuJMPE7JA7cl3
Tu/RRDyzs8K3pUthW+c7CTTCOosrEEvnOJiVr1971cJwCSQzhdZkgwGgkon5bCaNTCTgsEADIO/46Sw2l8fjMGGjcLTV6g8Gg529oRyPfro87NTSfouS
L/PEEzG/w6iU8JgU4mrlY3MZQ2/S1pMOYekKe+I3v8y4SKYVcJbr98cWEz7h8eIEKpGjvsypEeypceAAQ/pP//B7WSbjuYmEN7+xFbZ8c3+CYImM+hea
LpSyyvZeyRyxSm/1hNayefbS5w+2QnTzaJnAFqt0JqvZBPFLBBwmnfquABQsDkcgUah0JpvDYQHKoR5OOtVt+LrGYF9OxL7dgdElF3ZoREofwB8A3YSY
Sydjr3/5S38UisgwpoKWdEuWE61fV4UNhNoZ78dlUhmjvsXBYvuzacvQ3BIJG+bJzeH2lwTl/xn8kh6DXG6o1jlKa67aP45jsJRcB+EanIzK6RuZLVEZ
bL5wYj3P6vUK6/5092KVCG+02m0WE+h/JaB/YdAoJCIej8NCgfjJFBqDxQaOATPm42SnWm21tzv9gRyoA2fHYtxjkKr9gD9+p0EpZh7il3f+u4pxMEqa
ya6Ak5wzu1Urze3X1LiDmk5QZLFqFdO+0pFbj5iziJF4qmeEfM3Tr/+Mov2B+3uuzS3gyegirsYWKncOqbsILxjYWiRzqxz6G5kjVZns/mhqo8gqD5L+
+ObBDYrMFqsN7/GrVkiEPPa7A+AeRyh4IgkEABMInQJq29N01CpUNpvb3R05jYh5vTneqab8ZoXGF4tFfHa9XIg3Y24LFibm49eClm2wmCgxm9dA+dBq
Owcb32+IfuMGE70SoZBlsf7JrstKeJbi+ksR/er/sqP5P2i/47J2JIhYYGeCUWujuXexvLpk5un8hYbQL0YobKnGBOyfzpcVSNIWLu5eLGOpgFRGq81q
NmpVctBUzB1AJkENoBCIZMAfOp1GA1rhUC/Xx71aHkz2rbacQcIid2d7m9mQTaX2RKJhD2jmBCwC+raa6EkEo/IYL1MqmFeb27Uq4UePdr/xPPmuFxmf
Dg41BDvfur6ZU+i30oRVr064918k6vofBz//QOmRCL/iFlEcQyBdbo+ny5+iIoHJaHJ6ha8kjkxvdvgjGWBBqzWQbx/dIASmQKYxwvyv0yhlED+IABoV
UIjwLqQ5fhqFQoGvvb/enu+3SrlCtbElZ8H1t/NhAwaAwhEMB5wmtZhLw6MusoEjKTuyzGSwBEImn81iEOQfCct7jfjGhMQR7fjDS83TK6beoiHpflU1
yiZBI/3Hj86flP9M/1z84Ueh2aZt+i2xtXyjO/r89WsjnvKawwXsdxJHrrM4A/FssVp2xTZao4slNIUD0qfJbDbqtWqlXCoS8DisuQLABXOB+Gl0kFUB
qbDot/vZca9Rzm0UKlI2Fcyb56OtXATMbiY4IOuVIrioOAuhGvu23jc6icxkUAQiiYSqWfhxe78Ty3UucMTtUKC5TNA/0XksxPSNnQhb8J9+/GUZ83nx
P1ORxUW8OYMtSHy1JaE51f68ZDr50P3lpw9DjvMK4Ndb3cF4tlBrJEqtvdOrFRydL9fojQYDgK9SAPsL+Rw2k/GuABAi6e/4QVCD3u7hajLsNGulQkHC
BtPOHbR/xKYU6B0uu0kHxnky9vV4pm+euXaWl89JJByBL5JKqJaFHyvtSiLbHrYGpXCu8uMiv4cQcA9mtDAdC2jkNDQWoZCFdJ6cTQtPK5mU1hqr/vwN
wWoyR1iqfujG0JEtIlumt7iD0fRGpbvZHZ1cPGJIbLFCrdXptXAXtUImFUMHAIe/awCFRAYKAIFJFYP6/nADJ/zOVr0uYhLRrzeA/7nI6w1bDfo7iYBB
QKa79ZSOspkb+UUHrLdNFIErFPJxhtWPP/z4542N9sdfyqm1zB9rH2jZ0enxjpEozhWLGyEjFY1DoRksocFM0TOFf9Tpg9W//HXp8yqRzjliksqT03Oy
cAfD15rdwZAyVO53948uHtBkllAqV6pAc6mGe/RlUugALlDg3QWA8xD/uwDzo5Hvj2A6uzjZ6243xAXU68PssFddjz/QhULYN1Nxr/fne60Nt1KIehqB
KtdMTPkSvoi76sQt/fDDT3/567dvf/3jv/0x/8d//0QPt5rtTSfHuD1aKcadRBKexKZR+I5fPBUJ60+J1J8+LC6gqdROQVXsHFzM5LLkyWxy/kwS6y13
umJ/bzx5xFA5ApFUplCp1AC/ErSFUolYyOdxuXMFgAbUuQJzIkHzo5HXp/ubq+npwU6zJhVeYLBg2rncDcmET3zwl1wmEYM8TI86hbhXp+JRKSDer6un
MhEHFWQufPzl66+f0Qu/fvz88x9//LhMcWxu1UphpX17NNrKBFRag06pUhoc/uBPNOqv6z9ZiznTq7k3fQEDL0+mOXjE0QUypVIlYaEfyb7d2zcsiTZv
zGQKJTwaoVLO7Q8IBBSYe4ABkyYFxgEIYwLcnwYa09enh+vz4/1eq6DY35lcHPWbxXTELeNptSrAHzZ1nqMmw3YxE3PBxQk6CfcS3OOFVQQMlY/F4DFL
GOzS16+rNKrSUcz4jBZHYbDTbhaDFnegEKVmwuFYIDXAc7WJzdM3AohOnc0Xy1a38eC/RtD4x2IhC0VQRMGsyGLzhHP8KsAelVIul4L+SST8DwrAvEl+
tz7AD/tSQKArML80i2umM8vR+enJeGernImH/W67BRRwMagfNFDnHqdHg059fS1k16tkIiGjdsl3afkiCpXN4rB5HB6Lq7T57BGPxx+rdhvlSiG1ecVH
aez+YHRjezSFiyQihckVypS29k9vbh9RYpUJNG6p9Y1iPhPN7JLpsKcB8MXzFzQhfGj/uQPeFWCxmMx3D5DJ82IAKjKw//P99cXxcKdRWHMr0N9fn++v
Joe7gAi5dDTkdVpBFVHJBWwaEY083c5O9noN4B6/y6pTqV6tgTWPy2VTSFwGidEULCS84UgzV/jr8o8/c7JhljsSz+TytZ0ZGLMEMq3Nnyy3905vETyF
waRzLW7QthVrja35Bo1bYHsOlycQzeGD2UqphPjnBBKLRMK5B9jvGswzKSjHBDjYvIL4nRzudzYLyZBLz8FDmFeTg/2dTmuzuJ6KhQNeJzweJAbtHpmA
Qb3cTk9G/a1KLptJpRJ+8SyIc3a+i/5tLbmcThcpw4Esz9/AagNZuKFpZ//gAqEJFXqrby2/uXN4+YIm0LhCEKBaXSCaLtS32ju7e8Ph4AjL4gL0AqFI
AvHL5UAHIO/2nzuAz3vn0N9cABWYm//uGkTvoLNZysb8LouSiceg3oAKF2eHw51uqwqYkEtG/G6HQa2QingsOhjnUC8PV9PJwWBnp9faajabtY2o2yiV
yWRG/wYwZg+046PDk4vLm0cUmasyO3zx3Pbo4gGFIdA5AoUWNDd2lzudr9RbO3uj8cHhaHxP4YuBiMCXRDrHDqz/G34JtL/gbzEA09A8j8KhBoWA9H95
cXYELFovgbrjsuiEFDwGqgB+MTk7Ptjf2+02K+u5dNjlsJnmEx3sp+a59+Xhejqdnk8m5xfnk/Pp6eQMXM0u4QnwuycEjSPRhVoLCNba7sn1CwqM3Ryx
Qmtxun0+fyhWrG1tD4Zww9/xySWOIwOMlwGoQAsJPN0FBaCXQfjCd/jc34L4N/PjwFwP2HM1hVtwh71t4IFE0GnVy3k0ImTW28vj3e3NFVDvcNBptar5
5Foo6HGY9RpQF8U8kJIZNBLkIBZ8w+kIBb4R9HzEIJCoLI5IbfZEsuXWYHIHxhYqiyeW66wunz8QicST2cb27t7B4fHp5OJihlBBEbBatPJ3ss9ZJIOn
1CTzG96NP7f+vAqAxg2wBxavJwgfGPDseDzoNGr5eMgNACqFbFCd8aA6QHkDPpqeHu73t6v59WQs7HM77BazCfQnIL3B/pAr4IIOBagDHx+EIV8olkqU
eps/li03u+Pp/RuGSOcK5Wqd2ekNReGH3+TL9e4u4NgJXNO8e8GxFDav26aViYXQ1kLAI+gI8bs6/wH+b+QHxp/Xrud7yJ6zc+j/4/02SC3xsM/jtBrU
MhGXPvcSAdwXMOXxZgoDolErg3CIRkJBv8/thGoYQZ+oAy5RqeQywFdY+zUGs83pj6Q2Klu94cUjggG250vBoOjwBCNrmfV8qVzf3No/PIEf+Ht7Bzes
c9Q2F8hpcjGAyuPxBUCHd4HcgdQByefvuQfaHqB/e315uL2aAfyAtDe312eDViGTikdB5nfYzAaNHLZOIGfBjTCATrDRAG7a64DcWtjYyOc31jPJxFok
FA6GQgGP1+dxuX1e+Dq/LxBJZArl+vbg+OoRZBwqkwd4b7Q7waCbym6UN7e2293dw1PwtFd3D4/PCJrIFGstVoNKJuCAuRYQnQe14INvmHcg/HkPCvHP
884c/vfnh7ubOX3OgBOfn6f73Uo+m03GI0Gf2wVV0KlhCRHzOTRQMaDDnm9n58fj8XB/sNPb2et3trc2K8VCcWMjt76+kS/k88VCAfy3UGn19obHlwAZ
Fk+iswVSpcZoc/uCa9lSrbrZ2R0M9kZn5xcXl9d3Dy/fX1E4MkusgCuVACWTBTjIBnqAi9+EzXqvvRD+39uG789PD3e311fTi4vp7Orh+fbquN0A7IAK
hAIBP0j7ZoPZChwB+giRgMOgADeAoH6CG89urmfTi8vJ8XDY3+n1+nCzV7e13evvgB/3xodnF7Obh+8ISJhkGpMjkGsMFsD8WCpXqm13WvO0c3wyOZ/M
roECzy/fUTgChf7ObtDZA6iMuUBloB6s+QADOx/C/KAfXM0C5n+8v725uZ5rcAHPAez2WvVKPpdJJRPxGNwd5nR7QX21g0EUTEJgkubAQXReN8BDIC/P
z3dAi4vz09OzydnJyeExZOL5+fTy6vbpOzA9BMUC1Uqln6NPw12RrS4oGr3d/dEYZB6Yba9v7h+fXl4RkLbw78MVZd7dzy/Bv7k6MOXAmgvRY+foX1+e
n2B6vL6+vpxdTE6Ox6O93X6n1agV8+u5DGB2PBJdW5vv/vC65qvB82mOD4OJx4aEIsAE9vL8CFgI7AD+3d0/PMBPZfiOgNwPxmw6gyMAwwiwfTCaSGdy
pVK5Aiput9Pt9YfjE7iFajK9urp+eHx4enpD5otrUMCEC4IUtvnv8xbpvd/Bv69hoVAgJcKnfbi/Bca/vAQhcHJ8ONrfA5ZpA0KX8rA3SGeyORCi2dQa
CGg/CE6oA5ioYWeukIt5LBZo63BzY8Cv11cEget7aMx8iYxIoTE4YE5Tak1Wh9sfS2ayGdALFcq1eqO51entDA9h7j85A+S9unkAWB7nD4D+bY0K/9us
jsfDVQccXPaZGx4IAt9c+BmyGHLncjadXoD6dTga7vXawP71aqUE5ie4mxbgz5eKG1nApxjMmB6n3Wo2w5UZg1Ytmyd9GhWaBqZjuDJD+M39cH0MmF6m
BK2C0+MJROJryVQ6DRJnpVqrbzZa7Z3BcLC3Pz6EL8pNL69vgedevr+9r9Ci5uuEmPfFKrhoBciK+Y3z8G3hv788Pd3fXc9tP7uAO5YA/PEINgrtZr1W
Luc3NrLr84RSrpTLpWIO+uNvW6E8PpAkQUenU8mEsKfisuejEcwOcFFp/n8Wly+SyFQ6o9nudHnhvqN4Ip3dKMCNa9XNTegB4OtOd3c4GsHdwCCPXt88
PD6+Ag3eXv+mxtydc5PDtee3+VsQPz08PQLCzvuCy0sQt5PJ5BSw52A4HO31243mZr1cBJLfyMEtgJVaDbgDpvpsBu7mikXD4QhQA7IJplcw3r3356DI
gKopEPC4PMAa2L+rtSB52ZwefyAciUZja6n13EaxXKsC8zearXav3+nu9Pu7A+CEE1DGrq9BzwQi+fEZYvwO6Dh/22XwPVfpO2QMQH5/+55yAPg5cc5O
Tw4Pjg7HIHp3uqDJ2QYBXKsBBhUKwFzFCpRyvlAA+kAV0sl4NBINh+YbA90uJzztrlWr58MemBWVcgUIj/k5dUAzp8vthXvW4vG1RDKVyWZzgI4luBcV
FLDtznxDebcHutXxMSgEEBXwAswB9w/wI8zgW2S8zD9m5fHxHr6fyv3t1TWw+9Uc/eUMEOcM9JcH49FoBNjT73Xb21twz2gV7vbIb4CnAw6HZwfAj4U8
KEtAAVBwgQZQgBKB+d5Ap8MGo8Jqge8RAMTmcMPtdgB6IAgqcxhwB5A/AzJCFrqgBCwCt9K2mnBy6faAF0AxOz4DRegSNhO3t/dPL7A2wbfLA/6A72hx
d39/Bz8CHMrVFST9BFoedK5HB4dAg+H+cLDb64By2qxX5+cdioWN9Y313HxvfxGAzxU23hVIJYAGcZBYY7FIeL69Ee7ZA3Dnl8ApHl/A/w4cUi0M90Qn
09lsFtgf/H0OGKUwD4HGnEbt7s68FgAo8z3xwLBXkEkA8Q2wNkzwV5dztkCbTwFnQIEBDcMc//ERkPFwD4wbe4N+vweP+MDjGYDzAP8G6G/ABXi+fA7w
PwcJBJJgGu6FmisRi0bhBs3g3M7hv0sUbvaKgUiJroG7pVLpVAakMvhI+cI8rCrVMkiijc35mYp2B9h/nohOTgAf4CgxF9BSXgCHzECBhOX1/AKWxgvI
+DOYcEDKAdgPRqMhxD4AVb8Lt9pvb201GpubNWjzPCgD6yCPwqcGCSiTyaaTyVQKwgf4E1AFiBQEZzQKHQL+wRsTgGJr4BtwBvxRFkoOQgckBHkZbkMC
Ajdlw+3YLXhGAZRjkErHB0BgPgW9/DG8AtUNdvZQoykwPFRkegFtD8EfHsKYHe7tAfC7uztd0L2Ax9sCnATwN2EQQA6B/A95v57NpgFu8A+w5x39HOsc
NZQ1eDNI8JDmwD/A5pn0nC9QdQC+WC6V4XelCk+0APSbwPrg6bbbHRDI3U6vv7sHYAxAXzQCXB6D2nZ0DOXoBPYmk78ZHRIe2B0oCkN2uL8/2IXG73W7
bXhMoAnP99TgM70bC6RNSPo5adJpgG0OLplcm0sckgRwBHoEIobGhvcGF3O2gGwDBFyAGAJd6VwPIGXggE24n7/eAFloe+v9XA48IdLr9UBGHezv7w3A
RD8cw8n48OgIWBpcH4I4PRgDGQ6He8N92ALv7fZgL9Xrdd7B/0b9ef4vzoN2HrEgcyQgbKBD6p1Aid/oA3SAboAugfqlM3NX/QYfIod9NVQoD0MIBhT8
NdxoX6lVa/C8EvAE7CfmSrShgKIAq8Lubn9+2mWwC69AV9uHZ3fgzbvzIzy9HagtuIKmB1mzAdqGKszMtcq84gKaghCATQTMHL8FLYAOOfIeAPACmh3w
BKB+j8+5weFZMxg62czffDE/w1UFZin8JuDBSzAO4IkeYDLQUdQBaxtzJeYno7rdTvu3o1Lwen6OByrYeT9B1WrBIyXzo0kgWmEswQepwUtYbysVyFbw
bHmYhOaNENBj/TeBQZmBKkHGzOMTgoeYob0B/uKcL/nCb6fm4Pmzyrtt6nOBz/AewzCNzk9INd4PpzX+LvCnOaoKbJjg/+r/v9Tgo71jrs89+Nu94b1q
8JfQB+W5jebXMGvMv+eSf5dCYX7T/ApezM0OyA3/FobpvHL/7WoO+P1y7mb4jHVo/tpv8jdk9f8I8z/KHDG83+Y7zP/xfvCmuQ7/46P97U/fn/y9l4DW
LJd/0+83Dd+lMj+eCO9Tmf/0d/nbH8z/6G/3rVTJVLq0jlfYPW6LVirgMqlgTBZIpGKxkAeawPkaIYVKY3G4AolCJhGD38ybLD6HNZ8kQbfIBm2iTK0D
bZiITQaTHosv1VosBhmhqABDG1vsaKB4xlDEbVAI2CyuSA56Gx18SR++osOCsx2YTDnzGVsAVwxEEglcLp53pfPVSjYHLiCAPlSnkvC5bC7oqFUGm0VF
+5I3cQD8ww+Yoe5rMrYqlAFUQp1eSscuLZP48NULpUwmB3hFYviuM6BDhIO8UCQSSVUatVgikajVOqNJq5OxgZZsmdFqEPNFCodLvJg+5RWRZYWUKdp3
fV2K4RLhb1KLSSOXyExODY+ExVN5cr1Rr1XIhAIwiYmkEgl8kUrA5wqEPB4PPBGPw2ODVhrAFUt5VPzqEkLkKtViPpOnNOpog+xHYeLX1IqJbv/wmRdw
itIu3Ccak8LTKXl0ptrrlFORFbJArQStoEzIE8lEQqlYKeYJBEAFqIEYtrxwB5hWTMLRpEanSUP5rI2VYnEHU8pdlazUjZTPhISwtIGveAO8TFaLJvHc
TpsvqJNxVB6HjkcmceRavQpYSCzmAwsLgDtoVAaNBpeQ+eCLw2FxhFKJiI5Fs1QOhwz37SteJmFyJayveFvRPZBUm6Wh5NtHkp6eIPQ4QjqVQ1dKlig2
pZLE1ckUPImAQaUyREq1lMsi44lUML2D8YIObqPTWVKVXicBz8CTKsUcLoOg8XEHOL7YouSQut0Gw7AWaReqTn7vU4y32mKvCbVkooDF0nLwNI1aTufw
2Uz68tdvKAIL+pRNxqFW5rK8tIJCIyg8mcHhcZk0PGrhwxcUmc3mCXhqtwhNlPModBJBqup3Q1Zf6qNYGNapvYa4WddV6Gh4iYIKfCTVWXUilcsiEwvY
gHLAnxzAeEAalVKhVoFvGVyXAw4XKLVqEZZn0AiMFglfrVdJhMb1qBjhLy/0PcGYydpKNr75PvQyS9kB2kMgKgAZ+DLst89fDr/RFFo5F395sFMJW0Qk
lT8UdVuzW811nztbSnv1OpXa7PSVDq7QDKnWIFPZSXJyMOAkUskE0gGLnxHpjFqD1KVT1jfoyoy3LVQjfJVMoTHqVWqLTalyaSROs9JmcgapAi6IC65U
qVJA3DKV2qCVctk8rkgiFDGVSpNLprZLxWYlX6FXCIVSGdWAH7s+SOOW2leeZLPFjQ4Xo2EHFa3GAZZgv5RPuRbx6rhkMq53Byj8yQGWisLOzhD06vUy
Dr86w5KxSwsYNLJ8sXc0bRebKadJFRmuChwm+c6dyaLgUhBGWfB5XysLdBFPdM0X2o58C+DVIFjVIMS0NofOYLYYjB6906kL6T12LV2g0akEVDweDtUg
IVHZMq1BzSMxSC6bWumUOg1qmxq+mRgIaLlArFKLFMveICW6HdqNfvK2fOPUJ/eKliTkMRe2VtXM86w6W7skjHCsVSb2ksYiM1gs2sr1yuLSCnZxaRmD
IKtEAgZFBaZeWEVfYJbPVgaNvlMSGBDUlN3xMhqzikGv0L/yS8a19CelajldDVKMQr3D6XQ4rE6TwWG0e7U+rcvotDucNrvOzJdZy7rtwEZNP5C2HfEt
WUrpNVjlZqVeqwnavEqzRuGQmHQSjUKukMp0IPuKmfKYo7fWrXAogcXykYVpV4pEhzWBqCXSlVBXpEUyA8NHs+kkCRZHp/HwJMrqIm55kYBH0GT8Khq1
gqGvrhLwDDSRvkxcxONP0YPVacnH2uToT3T0oeyjckiVHrvDtVVx5JPZuOrmMjVsjoEl99mtPofFbwjqw4aI0iTT8JViuZodNbZjts+u0C+q9Y5uM2kb
WKLRRNBs08r1KrlWazFrdBKDXKWQSpQWptHM9dI+7vZVqlbSkHMIez+VVw04vosqarIjFewOHiVA4YhkNsJG8xE2k0LE01cpVASLWyYQEUAfBIesYFZQ
NCxxlYIm0cg0LGuJgNBBZF+uiZxMWeoTVYfN8r7lyLh16teo/JNERyeJ+DwJV8OliXlytcnjsRrlaoFExjMKRUYNV8WtuFP9kLu+47H0sqZkKxRPrzky
ZbPbr3QqzXKlXKcxWQ1Gl8lhE3usFpPeoyZ7jPSliKrBU7JIDhn2S4c/4NoOZ8sQF5VEw9MwHBxtCdRIHGERQ8AyKRPi6jLpDoNfoBBQRPQScoMjUjCE
FRKGscRYpS/RFmgrq4sLWUGO9TVEk1NFPgbO6RAcKxUmFpskFTLoIrFAyGHJxEK7RCsUqaUKuVwtl5vEUrNMyN0qRiLrOzs5e6HSzeY/xcPZZsgRs4CU
brcHghGrPWIO2XVup9Zg0Nnsak7WofqsEdtEy8t8o4qOoFsMlbKIOiFTFzloPJaGX+UsU3BYMg6PJgB4RBIKtwTmu9nZ4vni4iV2dQVUrCUER1wiAwXI
VBSLSAZBsUgdoRY8Aiw+wDPJyARVQCXD48VCE1MBiwXMxBIW3+owGI12q0ah1msNSoNablco7a5ifWu3+fnTsF7tNfdbke2GJ5A2eZxmp83pKILOtVlJ
ujU2s0xjsGrVJqtObqJzvFy3SIQTUvhclo/I0w2QM8YKmrZIoS5SyMtkLJaMgut5y1gcGYNZXUWGp2fLpzenZ+dn55eoRRT+ZnUJS5hhcEsU7AoNtcxc
xdGn1MUjbJp1fbBNEakcCpNcRKXyqCK9WC5mg7LK4HBMRo3R6LJYnQ6/U6fXmHUmu9njcydiJpCJLCar3RHwmY+/HY8/93Ipl9NiN+dKW5u1Rr3S2ihE
TEadzWRQ64QGg81GNlK5ZBGHAWqqC6s0jGZo7BKRgFsho28xeGBcZBmDQS1dI2jU5dIMvUw4Xj1Fn6MvMQuYheXz6RIas7C4iMKsICQsFkckYShkAoFI
XCEcoKuC0yiazuPxWXQ6gizIzA6r1myzWA0muUGqN5utFrs74AsFAGZPLJVchy16Ia4Ged7ptugNvtDCKgqDx6PRy1+G/Vq3u9Vrb2+CYajUrHoVdo1V
xgU1WSCnyjDsZSKRxqDvXQfV42PslIQlr6JxS+gVAu52CUEvLK0snS8v3JyhlpCFxdlpp3cIZrrjyQJIpqjZJQq9sowA3RBkGU1AIxg8E83AUWfUKS7L
vJQjCEJHY7irKyitz+3wOE1BV8gpV2lUNpPZEwlFIpGgXedK5HNgxig0O+2y1ayTK5Vas91+uoRC46gkBLW6uLKR3xmC2azb3qpX8tmINe7ymA1anlAq
oLI0ePQSkcLHE9x98vYxDnCZhQZp5ByDwq4uX61cLV9PR8tX06PFm6uL0eR0Ze/k6mjx8Or06HC8eLV6cbaKrNygkNWVpSsUBotDYwhEEg5FQQhHKLu6
NECWF8l04RJaojA4bCab2x0wqtUAoN5sh6eUfT6HM+BxpVvbjVobzPNfvFZ/IL4WDnjsHByoZTQiFrNaTa/Fg/Z4cXAw2M7Hk5GA2xn22EwyqQR0lQS5
jIjwxBj8lwNe7gyZYi9XkaXzpdu7pZXrm8XJ0sHl+Xh6fHR4eXBwfLJ0fjjZave3d7v949Hi4sVkvLh0PENWJ8jSMn4Zc4NG4TAr2BU8KF2zpV4NEzZR
aQurXCHdxHQZlGqLwx2xmzRqEyCP2WjvZF2hcCwVDYaC6/u9nb3R2WGlYnHYnC6/y1E5/7KCJ2CIZDKY4jKJcCQcCR7sh8M+t8cfitisPo1eK5DwWRam
SU21iNna8IZyPLtAn94tjW5vLpeuL68vzyYXhyenw/Fw52zSPzs/PxsezI7b+4O92fnZxWBn73S2cj5bXZwsL82WF1cwWNTSLcCOLC7Oxiv3o9XTOKJD
KCqsTGI1SCUcLfiyakMWEI12l927PVlavchHY5FYej1b2kwnUslsrpBLRBNweSDRGe729o4mJ+fdw24hnyuW84eL306P625fJBDyu2qbFpvPonGK1WqX
mx1kO0gd7dbebGVy97B/8zBdebw5BxQ5Ouwd9vfHwNg7o0Fvqzfc7zQ3c7Vmu73ThutJ7e3JZP/i+mBxMjkfXd0uL10fzCZH50fXy6fny2cXB0zZJ6GN
pZH4mCBkRTKBRJAp1Lby+Zi3NF1YXEVj8Iu1fAkMfq12s7RVbff7o0Gr1QAzW/tsdna6dDA5Oz3c2WrXN2sneND9Li6sDOKBTDaRiIY2vTaz0+AwKVQu
kUGmwY5s1zj0Knrl5nZ6cXoBF5L2BnvDfn+709xtb3UbW416A27B6BU38vXNZr3T3R2MB432fq9zsn86Ojs62T3dPx4O9g+GR0e3qOvR9dVBBmHYREae
wsmTGhUSlVKWKpf+P6bew7nRZEnw+8ukiIu4WOkiTorQRSgUd3G30t6ubrVv3rzpMU0D77333nsPEIT33gOEJQmQMPTed0+Pe6r6wN59H3vYZBPglMnK
ysyq/GVnMDlaFuq3WByJSKOhwMjMjo+XV48XF+g3opwZHj7Q+DwW8cBZYaAwQHegrh4Xp1c4JoPBZBAw2xd7g9GwVEnFd3weu9dujencfovEbzlPHuCI
NAr+jy9/JTy+3t1cXp3fHZ1M5sNBfVAe9uqjdqffqbV7o2mz2RlPRoN+b7xcjPeWs+nJeDlejRbj/WYb/O75/OJ0sbq5v1nc/3LFZhBNXo5QJY/H44GY
p9jbG8zOVnNg1ARy1yTSzXR4sLpBPz68GkyiMdMcW8du1hGyctbOqFLnTBzYdQhY3O0LlUrB9eqZnc6kVsqk0xGI7gO2a7pa8DidbfsjnUr4jfA7ifTl
90+fH+9my/P9g0l/UB83B5VWLdeq19qDZqvRzJYr1Var0+lPxqPJQb8/2TscHnXGrUql2G6VQB/GR3Pw5vuHx8ernaexUESmEdhWi93m8PI5eueiPfG5
fUF/MHF2vVpd3N2+lshTebyAhJeQKFL9a/QIiYr5iNYVj8UgYh+vCQ/DTiUXCjYOMwGLUlqoN4uRgCnmM4bVJLZ+9fALcj6H+/XXX39e83/2Bo16t9xA
eDNNeNoEIz+FXLlSq7c7EBzTbrY77Va1Wqhlo/l0ppgCg1dtDGfHR6fnV7fPD+1buYBACIZz7eHlMxEmhAxce+1WMRYMlGrTt084itckyRbL1XU0rIkw
jJDoS6/7NQQDvrKn4hIG+ny8fzasF3O1XloqFrDY6pBdQrwdnR0Ox/22pOiwhavTizcCnkwm//zrNRDI2f5+Z1ColPPVTDlfaZZh4LBczUUg+qRYbLYb
jQ6M5FayqV23xx8Mg50zkc4X23uQ/3O0WBwN/OfEWTqoUct1Zqs9v+tyOwPgfe3WZL/Sv6DhP5GuY7lSDQKjkMjNOvgFIzzwzGDQH4EZnkA4zeFAVCZu
nU1GvQMU+mwxcTCAQD2ymRy+zNYoB5MZ1hTPZJPvp7lwtHFHIZPBj09Pr25Xh/VGtVzOZ1PpRKoAY9H5fDoOY+eFIlB3pWIuHUvshl3AR9Ur7R7PTjib
qnbgiQUEgiSMmgLz5IFuUJk1WpNjcH6LRg/StV7/qFOY7y3FOE4sW6o219HRv4nKDWGsfQyPbGbw2Gx1enp6spyZtdn7aSfTeppXXGKxKVgEs2jy2MwH
g3B9h3jMFAjESg3wO1WE/s5yi0omPD5hXx8X3UYhl0xFEvFIIhnNFXPZzG42nU5lCrl8oZLPJiM7HoNGpVArFCqVIRCJFavd8ajTKADdUJnMRgSCUmqx
tSuJXBq4nnRCPLwbL1eaudEqx/FH08Vas4vwi5DbXeuIIoJhAqN+hCCMzi8ur66ury5O5weBm4fDjN1qrRTCxlqrXMg4nUGHuzCM54IrPFes0WjtnlS7
Pxr1zgsbGwweg4T7fHvSLOVSMQjcCsWSiUgqk9lNZMGuk8zkMvlCJhvdNSkUEiGPL5SqjY5wfW92enPeTOcvqVTC68tC/GhTeVLHj88Ph75M6+S5Dzao
zl5lJqlrzL5Yptxs78HWwrD4sP8eOIQd2D+YIgwjBMB0f3dzfXFy1N9tnC9/JXyKWwwmRz7u0BkS6WjMH7Ro+adUpUFv94WK/Y9YCpMr55AnOgJbycI+
nc8a5Uw8Co/vQgE/pJX4IhEwiBDSkEzmkjG7XikVcDlMDk9qCjbOcHQuZZttDuzY1EI2GRNpu832XbBvXNfDO3GKVKEiNKZXJ+GeTKV3R7PV9t4QiTkP
/y3gi0Q4h+OD2RwymK7X/KhbsIf2y9pl8iIZDMT9YZ+DL2STksmQx6ZRiQgFiswZzTePPpJF5t36YFKpJezSIwWFR36+Xo6LqRi8ZuP07vRcBr0SOE1G
ncO9E4E3m4xqmVgq4nIYVJbS10LrCqN8frYNtp1BxK6VM1dVm4vGBHNpv/702/SSyKe19hZ10aler9XZd7PVDmjpeDQCYw/jpzB6jATcu3t7o/3pfA2R
uru/v70+X0yaGb++/ZLpZFO9oN9soJOIIipfSNDZXGqr1lSqjDcpYmf+OzKbb/QaBfjvC5ofOFsk1M1ykI2GvHQc5pXDI1JxQHs2q83mqNE9wdJZPD5P
wOdzOBye3N3H2q+cOW6Hs7dt5xEOs24l+ygg4J5dXtzg6Rq7U8QX6xyBvB7DMlqsFqsjkCgCLQwj1J12s4oAROAZZyQWS2RzQA8AJXZydnl9fXN9CZRO
p7BjVknf5jZHyO8MhJwep8WoUMtlJpOPrHXu9n/AsjThPUxUQGcar+QjUZr/Q5zmKe3dTIq5RMgN1qhKrdEalIfHxyfAsIB0s+Obk06p/0CjMdg8uauO
N11jTZ1iihrr74cV7o2AR8xFie69iqD0PjFnyCTacDusU0+mDKXRanc6feFkoVJvgqZn47uhYMC/foKhUGg3Gk/nSvXu+Gh5crJaHO33a2mfhovLEW4P
WyW7mfvr2VFvR8yl0rkcdyyU+54Z+AaviHzLbQkskP/zMMuwRHl6nBT5ybCDyJvRCFHhXA7rfA7G5XQ1XyxuSUwWg/zpqFi5IPL0OayT6VIc5NNl2fe5
kI5W/YGnE/K5Kn2/2ezW5+jt7k+9aL2nx/sJpBelzmix2V3+cATh/4AHwnMCgXX7d8AcJDP5UqXWaLQ6YDm0K+mAiTO4tn++aR3J9yI7iu2zulUn4cjn
Rbkjb7V8vxP/QHV8E9C1De3T8StFLGRiuDbWR+P3OizwO6w6EfXtejGdDEfLKZBTKKvd/sHJw2cijUEhYa5W6NCRXvoXwf53dR2bVysEZRlc0zqpFnP1
ilbrTVbGW8ZubWCOXap3rcxJCeH/qBTwsnE4tj7kj+wiPQgEIEInmkjnIMAILOh2vQD8FSOrlYhRMVSl9gjDwC4fJ6JIeXh0v311vbW9vXF2NIg6VViF
iy7ls+2+bD5ZbwzsVbW4zC7KUBWmmPHz5fGo1wS72VUHnuul4WkqMNTr9b3j67dPeK53KaRzFA7TN7JxU43ZnMT6e8eEWdyj1arDuwnrd5SA6d7SfuEa
XN5Nc4tHlHMh/0ds9scy8Kwtl0lB4UcYUjsQYAT5S412bzAaDbr1lFdNJHqpmvDogcuXHqu709nd7dPLwwPq+eziBo3HbG1sbfy0sdQ5lEKBUpPr1PpJ
g6t/Ivr+g3akxU6NR7PVqJoDmxVwj2KRnXBkB7n4EI+nK9Vqe7hCK7vM/U1VMlXTfghLhZhyzKy/mJ+3ouGAP5iLF7rawQsOyTfy7hZrQAGicQTbHYlr
CKUr8O7Imv8TA1MAbygg/CWE4TKZzRfzw0Fl10gTfi5lD8lfKhKT2MmDqTpvD6f7AyCbB9skIhZLxONwaMm11PIgM3krqWY29Cg1tzFb1m80qH07PRON
BVwmmO5hg/wfl9OoM9idrkCqXKjsjZYkZSvLZRq6uz9Wyza34seGYd4/5qWIeeDd7uJ28N3lPY7Gk+usvkimfZDO1n3HmMYTXRksd8fT2ewATC2E24Ap
AA/CL8qXm93h4eLs8ubmcjUseAUHHjOxJMYVcVwBZaiE+Jy329WomYtGr8hUIoFCIpOJzK5KzxTl7eliMqrWbte4K7zlO81PHS2h5+6Dmc4kgeUQjmVj
Jo1SJeJw+ApXudZtDxcrPpmKU6eSrFw8wzbRUAl6VcHk7jVjvqnZpghJZve/ULhSrQ00v7o/atUdeoH1BC/2No/Pb+8fbi9X01G3Uc6n4V2XWDyRzILR
7w2nJ1cPrz9jf365HOdMxHTvnEQQKbQGo+oW4f/g3q6PB/Ws95zOYcMUKyYJTdy6UshM5pAtHhTzrnBiA1/7J1k/oqW9HUfzlUYpm0qlgXILcNhcLl8g
VZsd1ZPTus+Od/jxdjPrQ1rnSJVz4pnhgG4cSF01TohgtuTCwcsvZI5Ua/VFc40BjDN0ap08imlvXmPwRCJwDB8u5vu9ZqWAXNlJZ7LFarM7mp7evmAJ
YFxJ2LtJTHr1u4xksHmCkYix5NTLhUwyDlgHvWriiStWyKQCDpfkyt8UcLITid3mFTpY18aQuka2oH9wKXHz5q7ToLW7zAarRsaTCH+dDvb6B/dkXzqm
Rjvq7atERcynfePVx5IFN7lBEKtMeLpEHwrHgJ0Ubb2QmGKN2bObru0d3hvVvPPNjRVZUbwlM8FAsGhEyP9BAEbwykK+UKq2gKe3unnBEmksDtjciQ89
D0uXMPsj6fphm5gI2rQyHp305W41aRe/iOQatVIqEqIpvHZ174UhJynJbOp4ojf5N2VceVghWjUtAmquz1/iyOmM06xV2h1a/5XuECuYJcxNPF6Fxzfo
3/+YNsptdo3oUJwouYXbAqXYF9oFRlrpmcAUqUyenXSld7Bi3JUn0p+OtgWhaybMDlfJIEoJ4f+06zAOBzb41t4ICM8TlkTnimVKpZRLvq5Y/moIpop7
D55UfJqEme9sCu7p6qjfpSi1Br1OpZDSbrVbB74KkXa/FAzb1WG19z2zonOqhy2L9Gy5BNpXZKdFDI6Yj6cR2Ig7JtrrJxLhqn3L1ZkaH0LlFBWFwRN+
HJLN/rwNw7LEit7gbjrvdszpAnjFPlMfLh7w56y0s044o5iGLI3Z6fM5TCoRC/J/loeDbgteTW4Bo/RwefnwM5HOlaoNFqtRzSfMk4ZwsT2++M1AktOq
cZ9VLeZQ8E9nh/ssrcFs0qvkEjEz34ucmuLFbjDOlO30e6Gtq4mOJzoKh1i3RNKNMOhqdejnx7grj0eb8UX0OisHmKpYhty1g+ISmGrct9Wgl9OkahIm
HFFDtljMdseOPx+6YMt0jlCqNlrc/MKYupfuEB3FjWM0zkAym971mBSQ/3N/sTgY7nWRiwSjw/n53SuOAlMkHT6/x6piPXf8kP9zb8sIiZFGKuTUyQQM
8m+PF6c8ncFi1Ckg/4SGsyn5d0rGKUrp7wjFG/d3j9cB/cDFo2+z+Th1fn/JUZccGk435105NCpD6EQsoaC4tmjmGLVDpn4IKkm9nTEha5ZwiLMWjk7A
bawmIYNIpLGH0rXR8vaNwDlsNDcDEor2QOAOpZvdRnbXpZNxqYRP95fL6f4Iwcgezk9vnjBEBl9hdACnaNdvFhMX6dbB/PSNP6ZSEgj/RwUBTJ9un4CD
5LAY1XKJgMtGp6Vyf/yiJSBeZF4Es8VydUiiVR0sMkpg1hcJQuteJtvMKRXqwY2UzwmGcZm50KTxxyJ7jo1kt/B9IYwxjKwirgxL2BIm0fvHjPZlN+VQ
WALpxnBx+4lA5XKL6KOQUZbH6ALR+ni/X04ELGogQbi3h8vVHF6Umc6WZ1cPbzgyW6S2+IDPlIy4VYy75v7q6uYzmcMhh7rAebTr5Hw4Ab+oHE63zayR
SYVc2qV9jmOzPfyxlkPdH0J3ol0PBvRMGi3QOSfodhc4Kn1ii5jIt5Rm5dhF/43GKhAMnlA4B8y2vLCjSgFdvEHhs1i5mK9GWKK7VMbVMKbzAuE5vnrF
U9kCSmO0F3FoO3SzP9k+nA4R/o+USyP+8np3cbqYH88Xy7PL28dPOApHrAY6N51Nx3w6zufR/Or+9e03IuEP76CW3nUjCC/CG9Hg8fqcFh28TcHBiLdN
x1izzz8vpdJgu8oVqymVXsIhs+K3HGfthmyIpvAnBo5aynQUSSYRh0L+mWzZjcVj274NXzlQ2kfj9miSnzg2Id9dJ29GuCo1ZjWzJ+qTxeUzHvKLaNFM
NuSxnPKMnkRrvL9XSe04DAoBi4z/8nx3dX56cgK9lvvnT/DVSrMnnEglI149Dzc7vX3+8gLvx9km7ULcb9PLgI/7M80EPEO3Va+UicV8uqLUmaIZUhqZ
zSRSgMcVy5eYKgWZJOkx3e1birg8vw5Zs9u0j0dbKZOdz6K+kubGcDyZyg1mai2OKcaiuXrS5kcvg+lsUHZYBrsdd3IWqE5Ob5+wZKZApqL7d3YCrsQG
X2ONVLt7CP/HAHZzGhH3+en+5gpeh7u+fXzF4Mksvlxv9+9GI0GnhoM7Pr17fns+Ozm9ME771cyOy6wCOvQ3hn1nJ+SzG1QyiVjI0hic4dbqeUn4/ECo
qUwOb3SIVwkJZqniJf8q0YVOcW/5El5losxOrzMqPpsyLHaUgXC82O7fiuxlxU8fsCUy6YBIJ/0Du8O9FVhcju3j0+Tw9G4bA9ShRKWjWx0uszm+xZfq
1vyfiM9uVEl4DIRfBFxFeJPv/ukNg4cpcBqT0xfwu80KFna+un14vJ0fzlba43GzEPXZdFIejcCyQ/4PxG9IpWK+hsWXeor79Qcmm3oiUemNJgJOL7SM
JfSCgeM5vCMzBKPst2QGeX/IeFXzGMTb5NthzBcr9Y5fKMKXIjYzWxXms3sS6X/6r3XGgizVG06Gd6XFPRpPpHKECp2BrEKSZacMjtS2C9dmwGXRqySQ
X4SDOWp3d/Ai5TPSfrZQoQU62G7Wimmo45Obu5uz6Wh/oVxNe7XUjtuoEDLxHDcsy+O2QP6PVKTmkqlyb8G/JJEoJ1yRXKkgY00sb+9TMCfVlzFgI5Wf
DlBCKbGfAeqIjnsYS4QqrTOc6y2+MEQqgy0YSeV7q0cijR1qEEtneCZnVMY1rtEEMpUFDGiTBa3WKGWS4RyH8H/COwE3zBOV8Fk0Ev6Xz69PD/B5evmE
wREpDGDaIPwZOZf0dLi4uLpY7vcnx4KLxahdiPqtGgkbx/fGYtEgTClD+EUMqczoKkdO3j79MqBxBCIR8cpJ1zjbhoxUP8RReWLxSeMjV4zv7nr9+IxN
bSu/XcuN3lhtcotnywz2SKZc3TsjkmjcnTTW11ih8e0MZ/CIp9AZXInaaHPg1RqViH+I2saylBa31+uCN/SVEgHkL+FgjjK8Rfz8CttPhndcFGqNWiFi
4m8ns5Oz0/n+YDRj3p1N9yrJkEMv5xH43mg8uuYvSUV8SanZt8Rrgcn55W3l06B6wsHuuyitZ14A2JZ//xcak8o8jY1wROxBQlAQu7IxquF2zlFo9Ynm
8oXIAA5VtNxePH4iMni7u2jjbnP1UI6rZygSg8MVK/VWt4egkovZjPzWA4YpNzrcbhekV6ikMHeXRMDBVB1I3H5DY3EIgUkolYOtlUfDXo8OFqvV8f5g
POU9XS8mrVzEY1IJSKD9iVjIYwMWhFTA44Kt4cIUVlTG+0cB33/96b+FBkOnLLBzwNgj0/9PtkKpBIYdWqLGtS4VAwVby7fV9hO/kf6Br/bXLh/v+WKz
rzCA+yydmwwC47k4Oy9EdFMUgc4RyTRAHwRpMomAxd053n6kS3Q2l9vptFmMX/lFBBwWZi18+vQZg8UTYfsFYshvYVMwV8Ph7Hh+fDDanwre7s9mvVIi
YNWIaXxPNJkIeSBVUsLjslJ+p8lAmrvq7T0Z839h/N3f4SZoP6FfWvVQ/1HjSraJE0a4uYXbaixjJwSeRHyWaPrx+K3/lWb2pu/O3phGV6J5cCmITAMZ
L7fnzI5mpUjwFKhOnkCqMVrdXpKIz6Ezqacnz3SRxgwTtxxWMxg8ERcBMIEeYDEYDBaLR3LKuAi/hcsgoS9H7f3p0XR/fDBlPd6cznqVdMihk7IEnngy
seO2G9UQ4UiPmLWmwFD6lCqGo//93/2nv/tv8uo3sZ++/9+dUc6//OetHkmTLVs/UFg/1raE2r44bBsJDww//8946epyr5i/vqKorf7S6Kzy74OWqAqX
saT2JuVo4QYLhl+qNtm9O7t0Ptg10639QxRNAPkzawFSK8R8Dsx1hYexOCwOhycQQfsZkJDNhy4C6nJS7cNI6XD/UE74+fECui4Bi4ov9sXjsZAbbADA
h2FTm7sGgzGuSpjcrDH/P/2X/2DQdsn+f4n9R66W+h8If/JY0dMNzV9wtA+xGInQtHpi2oMLef4f+X9SKRXn0frJC19tj3fnD79S2Rz5JU0bru9ld2o3
eKDKlXqLCxhjTDoZR1h2G0s0TaDQmewuhx3iTxQSiP957wAe/95+iNDhctkMCgF1dVBv7A0Ho+HkQEnGv92txq1s2KkTS32JVDzstekgh51ByOEOFCpC
VdIq+FXUj//uO6vlU/bHf3Lit7iE78VGu4UWCxj/n+82/sKukQQdWqBykf3E3vy//vv3ykzW99IqPxPk1nDv8OKZxODKFniJO1MNmru3BDpfqtLbPKFo
gkHConaaqf45hiZQ6k12JwRwrNvP/gqQwsNDrzWDicFis5g0Mn77atoqtmAdiPG+kkr88nQ+3StGPUaZMpBMJcI+m1Yh4jAprxT08C2m03L8TTun/p//
8f9w4YkE7zZG78tu/ul/fOS09tmkj5ZI1EIcTSWSrvv194clqab75mIzPQvEs7HzlcK+0x2fPfhQTNH4hqH27spP9u9g+9VGB7BHEvTbqx7k/9zigVdj
sIAF7LCZ9TBbGtJzYMIpkrmG5IhR4AywmAwqCbd9M+8Vi412d28wVjGAtXozH1WTAYtSHUwmQfutOgXvjIY9/qGsvzluJ4W7iSA3K1dyqPf3h76Lwbf7
13+/8Rc1mb5/asdHBt9VrTbejZWfTR3eEn9gST5wvuE7fQa1U+tQucK54fKO2KNp6q1Lilh9piSD9sPV6/DvxpOM2XUxkumfvhCZQqXB6nQ5oPxrgAPL
58Bccco7AQtpP40OARA0MhG7fXMyqmcKVRjUUrKohJ/vTyYIv0gdSCTikJ8jo7jJn5pRswm/4TKJPT43L+3wGITEp4Jx1TlaUpUkKYVKSdEFQlO6mta6
+L9r6Qt8zsP89jz4f9P+mctZWKlWe07uCKV7R5efiWRy2p1sL69DGcEmgQz2XqPTG0mm5cSCN9E8usUA816htzrB8CPyD/FFbDAB7wCsNcKLCuEDMA0V
h7o/n3ZLEAzd7irZNCL28Xzaye86dSovsH6DTqMKGEOkT3uRHuljpJD73mQxiV8Gg1ZHirWrLw9Pl7/xsbS7l892kp8jdYXdfNtNg0lMe4xfPtic1+ij
DxvyLyoRVsJiqPzZ1nh1/wsZ1/F58rlCLS64wdGAlQHkJ5LM1D3uaG1y8Yyn8YBza3WA5WsyIHeVYQIy8x2A9Y7wglmFSBoqDv1wOR828qlspdFUcukk
7NPFUbcQdRsUzt3oLrA/FdAbeKgftOXmPnX7e7lGI5ZBdLGbyiPdn7aHjzgM8bg1oO0tL4hCGR9nw7qno7DpfkmiZPGJbwzCBxz+f/uncviyHKnVh8cX
jxgC/mw4aeYzQ8w1HoITTU5/JJUrh1LV0eoOTWSC4YcF2axImr0Sua/NWeMSKF8ZXpDDBL6GMaLH61NgtRXSmUJFAex+7NPlUQ8uYLEluOMH/otcwKTg
H9NG77j6TEb9RSiVCOAdWNYOB/fyejs+unja2jre698zhI5THIW06aLq6uWYjIIlc8V09v+rFnF58tBYeOhsX7Ns8d4llur5GfuIRuEXYs8cjr/e7PTv
JnPNXHt8fPWIpXCAOWS2ACffCAxSlUImAQL0zo9aJ0Mi+Z2g/ZAWANp/e74YdxqVQq4g49GB/FzMOoWIU8s3ePyQvyrlM0i/XjyavSftVwbuRCjkcJVq
rZqT4uEfnq+OF/cP87Pp8OwWQ9d0NjCoKy/f2qyXQl61SCbSql0Gm89qjN9fDmbpysEtnimUxfY/s6XuMz+Jhy9hQPt1ZifQn+n+3uHJ1d1nEkMg1wDz
HCb06d7pP2AC1h2AxBAKdZ3XibBP8FjU4+3l6XzS7zZrNQmbgv90f3bYzu/+cs/WGo06pZRLxd3OujkLq1hY7shPRF/6bL5So1bSExI6Hoe6unjBY06P
j0+2HgmS3OToeOKTOTvD8aCyq5PKxFKTxRlNGJJq+2Y2N7hDYblMSOw659Bq19PYf6FVNhhyrcXpELtTo8Plxd1nIoMvVcLavhA+o0PgM1KJ6G8S95EM
ZuQB4kPAYVBPwLk8Ozke7XUa0jL20+PVfFhLhyYkkQS8kccm//p6fTysBHQywufF0eygl1hyjBqtglJSC4EywOCYDMzmJvp+e4uiTA37k0HEFFvc0ybt
nEan0jnNRlcR37m0G7amx1tkDkei4/XzquLe7OyUj3N1B/Vqf4MhUSxV8dH89OYzkSWQyN4RKHoIgFjTi4T/1oG1EK2XMrzfhXqG2b9ny1m/WZawlxj0
1k+LUcnG3bgVKyBgkE7Cvd2djqvJoEkvZjMpxN+eGiuNQcnoOYVsGofOkHKoNBYZQ6LzVLuDcb9bCOROHx5PR7XdRCodi8dzte4Qp9KQTnDhSt7y2dI/
e8RCHIRyb7lNBNYbj0tDf7fznWPy9CuJzuIJJQjCBeFvrNkzMqn4bzrwdRkjuxkej8WgXh7vr4D9329nxO7ycLTXKGeA3SMXGU16LSQ8QoDu0+XxsJZL
+IE6FXPplC+7R7L9tFFjCahUGqVIoRLy+FKzMZgedwrxbGkGS2sseuVG/2yHlo1E48HUAVmgizeWbwQa8HVNzkAsV0VBaoLB5vJ4bLJ/oCXQdAaTzeWJ
pJB+AfkhCPoE4h+k4jU+as1eokP4A/lrB3BY9MvD7dXZfNwuRnQ93fEp8AUmPdDWaMjvdiAEURGPRSXh325OpuNuKR31QJdMym0/alvZQNhq9bjcbp/b
6/LGK61Ct9Zojc4ebs6uzhf31wKc0bOzGy/3Z5evSJAEmDqRdLm7P1+cbnAQ9mEoEolFAo6dNgXyiwRCiUwOMyy0WoQfolap/hVetIZH/VsSP7Ib47Ho
5/ubi8XhsFWMu5W4T59en24vlof9Vq2Ui0eCPieknaihG0rAfnq+Oz/aB52L7fgcJp3hd2+qA9O1E9FWIVKuDC4P24Ph3fJsm4vBCdI7PH80mS+VW/vX
OCqbL9VYPGEgTPvLjyg8iUyia80ufziRhdmdtWr9gsHlCQRCsRRpPvKs269co3PWAK+1DCEJ8chmDBbw2+Pd9dn8sN8sJXc8Rj4Zj32FHTraHw+6sAJL
NBz0uoArKhfwIUoK//MzxLn0GyV48SQTVj5EqYHDX40fj+a85fJSeb5SZfl5gmEnDykhk9niEsOEDqJnN1VqDY8uNtEEKpB6kUzu8OzEc6UqUuWrPcay
kXwgiRQigNRqmKLzTm+B7V+ziyB55qsaWmMUwPC/3N9cngD3sV3JQXdRwwXu8pe3p7vriyXsQ6vRqBYzsR2/12rQAhcVOEkU0IlX+HOYNYlkXbXLMa8R
5jaZgsXxCGaUTuers6u7h1c8TaCxOHy76eZ4frG1jSFSmQIZQhgzh6KpbAketMP0tXOyAGaLyCD7BEzA+wy8s4vk0nd8yxqhtl7Ea/WPfgXDf3G6nI17
zSpoptdulDLAvoz/8vbyeHd5cX4yP5pO9prFUi7q87ohFAVijtkMKgW8+zPo/M0NzIO+vrq8uj6/OL9EblY8PT4+f8LiSTS2BPLH0pXB7PR2CwYO2MDe
NJisVpvLBxZ6BRju/fFkPJ5j2XI1LPwC8+dlMOsKTsA7O0f+lfwDXS4E34XoIMSnBAN9A1u5nI767WouFfY4TGqgGGHnfv357fnl6QHOz2wMTLZKJhWN
BD1gUeuAXQV1GpeNQITWogjcC/AH946hoLP4AhksLJKptMeLqy0M6A3wWuVak9Xu8Hj8oXCx2u70B+PJ4Wx6vEkR6cxms04BmwrGGkqRUolwi97F5518
xfmKLoIAECD8z3c3VzA19RQIy6DTLCZ2vS6bWSvjQ5eBCAvf4XC/fXl7vL04OQZrHIgSvKjr9TgckMehUa3pfmCL53FBd+AKQ3QI+L+D5RmKZSvt/vTs
Fh5YsXliGcxlc3l9wXAknsrV4SWZ8eHR8vTsGsuQmZ0OCFsXAUGHIC8J5M/IkMYj8BkE/gZaz1zbQYjsg+Y/QEQUkl57upz2O5VMIhL0exwIOZrDWCM3
qWQgTp+ebi9P5ge9drNWzqyr+kD6APDygJuHFKzXa2CZdgQ+Z3W4gEuVKda7w+nZAxpHpDC5YoXaALGwgfBuLJnK5ks94LFOEf7V1TaRrTDb7CatXAzH
WSCA+BmEoyORSv5m8N/ZP2tnGP0JivjN9SXMDIbnwSf7e+VsGtIdfG6n3WJQQ9uPD918BiRl/QLU5+X56mgMdGsN1rwrF/NZeL4fi0Sju8FQKOgLhELI
PYVwLJUt11r9g9XN4wuOhCB01DqzxeYO7uxCpQqrzA0PDmdI5vvNJorAEKqNkDUn4HIggoaPoDCEQjgbQoT7xl9j36AjhuhNLPrt9fnx/vbm6gK0//L6
7v7+7GBYL+VzoAfhoB/yKRD+JjBhJUI2mAroLXx+vrs+XSxgxvn+wexgNOz3WrUq6E2pWEQybKsVmGpebuyND6erm1cMWA4UBkcgVYDm25yeIHBUMrkq
zAfeOzw6Pl6cIOXstnFkpkgOT6qAoQ8cczZSSAaidGBPYBbCO3uSSUcgKFBvIuCcO4S+cXF5CXTd9eWi362BQYVTEA7DmvE2ix1OBISISgRc6C/j36E7
T0Dwbu6A4j2GSvQAqVDXH8B04/F4Ol/AAXn6hIGhPgaLI5Cr9SarwxsE85KDWIZOrw+EB7QfyP4FUFigA0QKfc2kAw9EziCQSchS4b2jYpnwJ1TyV7MH
Ss8TbP/NDUQRnEOq0mS0126Ui7lMJpWIx3aDPo8/EPACrWk1GiCIViREQMBg+4ZIEtznT2BRIPCUs8vLi7PT1ck5TLu/uLq5fXj5hIWaiMbk8EQyFUSh
ePxheP2iCi/ZtGExkcOj+WK+ODk7v4Lgh20MeMPaOYQkGNoaQUODtNiv5B9EZwI9h4Oth+SlJ+RC9s311cXZagls4wmkzzSr5UIxl0unErFYMpkACxVy
uoAZgbhDMkhzEomAVQfZrQQsgmJCuBIPD5Cg8fT08vr6CZbUhJxvFlcoUcDWu/2h3UgMkjjK9Va3A8uPjY+OYRb+Kegy5BjdPm2j0Fg8gm6BARJIZaNQ
372trwYPjMHB1qM/QXzL4wNkz1xdAQ0KgVaHh+PxqN9rQwATwtgAtksZAk/isIgbZI3ZgcoErgVwS9UKEdBnbCoJGQ748fPPGAwM78EQE9wB6Aw2T4gQ
gEwWmysQhoyLVCZbgMn8ze4eWB/wKuccqp+Lq9s7mPgDOoDGwExQ5Ff87UOEYR8kgIjFYDFA8l9fnp/Xzb+GRIXz09ViNj0cgZ280242qtVqEV4BLpZK
5Vq1BLVMIhbd3Ql4gV6yOxEwtl71jjVG4EKUNdsbca0hcQ0IPV8kkau1BrBqnUDwI/D6SDpfROAE9WYHjP9wND6YIiUpocTBmpSvKBQahYZBWiwyFAhE
B04IHuxDiMy/rp/n5wdYEAMBWUAUBGj+ERj//eGg227V65DTgiAdIPigXq+VSoV8FlYB3N0JAv2IXJpEgvOIelurNvZ6uYGHyUQaD1QOMHJAb72B0Lr2
WBaWYKpW6ki9VCSNfbi/vz89mi3AFFzf3D88vIAevL68oZEH6QcO+QMjz5/eYLufHoDcPK4xHDfXYOgRIsRyDvkKB+M+vDdeh2oQIgbASDXbrVYT/ANE
MOWQVR0FDzITEG+sB/7FGm0pQbhtYGHw+YgHBSx4vQFexUNaD6uPJYDwFyuQf9KAHKO9fg8hAY324bW/i2sEffLwCAwnIBhgEb2hkIIR4AHS/vbpbY2K
gryim1uExQElH47+CjI4jo6gMh8gJVYhYwDyEiB1ZX3hHu5VQMGDSYDbW2xdUg+sah/SC4MeeNqQFKnVAoMLeK4wfd1iBSPv8fpg62MI3wVW8AI9KCEg
DqCEkLq4EBowmEwXUAchrbq9R0Anz0h1UwgXe0HoM1BBQNAZ5M7crl95dX56dnq6XNMtjo4OJyNYMBK0HsIyYINzCMELghxqkD8DVsQa/pMAO+66E2CT
CMCNzumA1zYdDrvdAR+31+v1+eB9xzDE6iCin0qnksk0UECQAlSB+QHwuuL7FMDKRifnUIbuIHjm4fkV6PZHeGIHATRgnd7dI5S925s1CwWsWWDvQFLK
cnE8P54D2Z8dwCsS/V63DVtbg+0tFIG8VmAtwQrcXRHyBpiAFLwLlUolEmBJf73c6PODjQJe0gT7tg/eM4Xthvc34bW1GIJgyqQR4E4G3kOqQaoFzEkA
q2AwBKt4CqEnqxMEP3ONgHLAYrgFSwJe0b6+gqSiK/g3hOxcQCLK2fkZbP9iCWyBGULOgViOAWQvQa4DEHkEFpVb55zAL/NQfnIIegY0ZI3+gWYcaCJs
6/qyKfguApYqBAKBH0UT4DWpJPhAADWQwgR/BVgElQaCgljfyh6NJtAQggWOEEvyAnxAkxhMyBXCKIKkn/MLeGceqkoE4gIxNQvQ9qOj6cEhaP9kMkJI
Hn2Yl9HpNGsINaeIMHEKCP8EYlpyCCwHgRPBB4EXrYUJARclE/DGKXLrFMEYZRAmEHAyEbgOMhAlMKOQkwLRHfA6NswH2RsOgQAh0BaYlgBrQcACy2dn
sCOQCQScoiukK3DBwoEHjUfILjOkPPDBZB9es0cQKL1ub03ZAFPQgLYYJEYVEGROJg1hP6nUuvVrBNbXB45xKo3ICCIl4Os0xBllkfdCkf+ahQOhOrUm
MvrrK/HrJTBGuCyQJgW2IVioeL4Awr2ELCAIz0HIOSeg3YjIwFpaMwhahOwZaHHBJAHoxyKUkCaCvanC/yChd81ayiID+VV0EnCAgfTE4cgn08iDvAAC
o+AnSKoprJk6612wVIQ5JvniegLqCD+k0QYd6CFEI5id0EeK/I5hggjYFKYHCFxtgQCWYHkLMOBzBKszg9CyKTL2+8BqhOwdCKGBSQKIsq8jsrNmdb2z
ihCgVep9aL8OPpQSRFrgakYGH+pHhAy0Ju0UkJmDiKZcAZE/sIOA37BWQTWIyINQqSYCJPuKmdlDKDqQl4N8Qlg5E4QyBQsZIxSdMULPGa+hQbD5UOt0
EOJbo9l4H31k/Nc6f42Lgk1fC8ha+JE2g269s6MQEhBMRCoicB3wvnfZhz+FOVxAA4Nd/H1ewAvAPCBALwQW1HjPT0DggnAegB3zFenzbyCZPQQ+g8Q7
4D9117AYMOiIxgErCvkLAXchrKTyO26ssGYu5ddPbk3nQnhda2JXDuompNFFJEmuvFZZ8AN8h/g0f4M2QlB4CO4IyevqtNvvwKTmV6X6lW0DB7QO89be
uUdrKlQDYq3q9TXPB7yo9ZVp01q/CXkX0oEqXG5VhMFUQUQK4pTK7+yi4jvtqoTkx5XXVKNieb1uIDuqtgYyIfwupPlfv69D2BFsyb9l1K2b12j+7XdN
ZGIQDFJ9PUnvM/WOcWr+6/P+zXvrm//2s79J2FuvaOSv6vpzdb1Kqu/PesV/bSbS6mrtvfFfX/P1He+0KRKFKinjpWa7Ta8QcVk0MpkGXDV4WMR8d9Hx
wBMA/gtHAOMPCIOVzYEE2fdCKvBHkDCqkkv4TBIeOqoipd6gFuIyUogNFVrLm2ytx2fTSIHvyOZL5HKFSgnr4UB3mA4LmYCXQVomAkrlcBGvm8dZY0eh
78QA/wj8LwXwyzngpcAslaqNehnlQ1rPIpGp+99s76m+Cwc3uUIWg8ZRKIVk1I8/4dkSGYwcCIXArOVwxWK+gAt/KZvF5fPAb1DIIF1WKlNoNHKliA7c
HYZIa9AIOHyJ2SL4ITrjZDY/SkQ0/tj63Y8B9I7vA1+rkYsEIq1ZzsKjsSSWWAWcerGIy2UxgZPC58MDKuBZcmBJECRGw6YDpwk0lydgETEbP23hWRLQ
AxpbqlaSO9FvuIH/b3dDRzb96VuWy8zdsaD+TKIQWCoJh0pV2M0i4sZPeBYwauUKMY8Na7CKBDIRB5jpMMaEGLgioRjYuAo+HkMWqM1aBWvDlGykUz6+
SoRVfCxoSN+idzjZODpud7GiUdkWjmUxGRwelZglc5hVbCKBKVaqZCKRGPhgMFCARCeAbw2PlUGf4OgzYTyLvL1JkxmNfNSHv6AFPAqDT/kOq09a2vx8
OTkQfPgTTkXyoxt0DolIJ4v4PxIMMhmBrRJJ2UIuFcyPQKYQsZkkHIFCo5JpVPAJfEGhCxQaFZgwJkckE7BYNJzCKZ2SxAqHVkifjLscU8BZTqYN7NY3
XtbHIi3IluNxHBpdwcSQ5XIxhclmUMkfP/yAInBghAYe0GCQB43CQDeJzODwBTwWjYD+8Zu/bBHoNNAfqY23hRXQ8QQcmidpN1x6x86/cLkumdyqDGhk
DbGChOGJyVIZX6AyKPkym07I58DaExwgNDwwByKEUSWXrvnKAqFYwJUo5Xw0Wy1jq7V8lhTMFEcZdrM/Mj58Vze5PEpjIVj6s+2bSvjHnfa2BYOF88cR
gnH8Yb7B0pjUIsrtctKIOmQ0TSAc8TqynU4u4M1VMwGTUae3eXdqizs8W2E0KzVOsoTkcZtxJDwWN6AyI1y5Wq4SmBXSTJIkidjqXOkGSyaSKDUqmdxg
ksotcoFZJzFoLW4yl8Vm0llCSHQCciOWy9UqMZMJ+iTk8eliocokkOj5PI2IJVQIWWy+kKhE901/4nv16b8wOMUcy9P53uU1ELalaC6Hi/pL+VzoVOCW
dZslPzzAkk/meAaOeH2CwWHuUSQK9ppIJ25vwbrDV9PVVb/cSXtsuugcK/M6tNM7jUHCJH4kZ9jf7slEjsaGxR90umueDy6MVC4Vyw16hdJogex8rdau
NptVPrXNpKRw5Ep4FRxPJMHzOgKZJVFrFWwCFWPWS8UmoVkp1SOHGzyeRMgCa50j+tHuIHjrjo7nW0vVMgj+2fxRiQPa7fsOzsC/LuiyjWvyEYmL5RBv
mFw60Gcs9B16axtF2NrehpEZKoWAB+JP2cLgrvDbp+jD9tit2JlR9Yz90Y9b2x+3tj6Sv2OlVaGdb6WynyIFL1HL11isVovZYNZqLFqjXelSWLVms9li
NCm0bJE+rag6E1llV1A1BcqisMSq0os1IoVc5tTbJBqpUM9Ty/lSIdC8AoWAy+FRRD5Tw9dI0wnO7zNjLcUI9NV+WyYfygxV7C1tk8YmCPE8Nk1GJLGY
QjKNgd0iorbIJCyOSkbjcGg8G4Mlk9h4CgtF3SKTT/CH2KtqkNcVWs7U5J7wG8keUXBg8+W3Rf7vjPpNBwssLZaWLnGaDfCPxq32anwynVjBkQrEcoZP
U/Xr/2xx/7M0WlPmQoaW1uMPuXUGuUgpEcpkGo1MxlMJJWAGRFqKWsO0Eb9pt6WSclAdN3Gaf2/6qEKznWxFnx+pEycknBhLotB5WB5ehOXBoxg2hsHC
EYgoChULxAdDxKIJGCyTQMHQ8VQWjUXgblOw7G0U9iYh8/LUqW8pamyC80OShE1Rvg9KvxOqaAQ+lyNkq9hUIUeq0DnsRp1EzhOIOVq+AGhGBStjCTbc
5mzdoq2F1YGiy78TMO6mtRaH1CzViyUiuUyjV6nNGpOeb9XrtWqbFG/TUn70SUtMCQ2tEm5/N5IcCV3zKxSOSaQyqEwyE88nsrY5bAaJsk2gEDmMcwpm
m/aEJ2/SyTgqfhv7QKIwCGQ0jcDe5mBY28xNJga7tZmTFPkbfoqUInDRcTYrfyqT6hlMgphPo4LJ57MZYiHfLFTy+XJYz0QhkRiEIr2YxyolPJ5Io7Fr
iKeq4difAp5IyW326WHc3uz2+A1Gj9ZtUlrNCpVaaTDLGTGT9Fs5z8j76SNHIyVvbg+4Rl0Ve0JnbvHxZCKThOZv04lEOomEI2+zMBQajoiCp0cXm5db
27cEDJqMQQ66tumgA3QmjkelU6mELcYxbtMvJVM8XL2ERFB4FBIsTsDX02UsFgMm47BFDK7JotFqjUalTKFWaWVahcQslVpsqUKpVfzzn3v5TKPYqfhq
RZtzV2uz6C1GizlVKhdL2bBFbtQK5WqDSqY1aiRaKsPOsvH5GB6Jy2IE6VLjIfaMg8KztuiMLTp1m0YggkYTCQQUkUgjEDAY3NHZGersDvjfZxc3uG0c
+QEDJuYaT9xmENFgz+Zhyewr1taKmOU/njbJAoVVppcKyGQORaARSARMsKvSWCy9XqnT2QxGm8VlVWuUerXebLA7beGAFmgivd5osridusl34/63zfiu
xao365PZaqlQLmSriaRPp1EZdVqFmqdRm0xEDZlNBJsQlUJ1k/WWY9gUsL+iafgHPGkLS8ShCHjc9h0Wh73ZvsajyKeYM9wl/oawRdjcvrzexhM2t7Zw
BDSWCknuVDzQR8CgQFPm+KbkKoGmAiODSaVubX0vNlhNaoPJYNTopVqRxmAEWsjudnk9Ib3THozsQN86ngrJRQqz1WpQa1ze7zc2UVgsUGR/6XfLnXa9
02yUgYWfLufsErPCIGJL+QyuiCxCMT7CfZs2fInq5yeEaxqRjsGTUHg0mfi4jcVtbqO2L7Y378+x2+CX3ZwNx4vZfLa62LrDbOGub3F4FAr2DYtD4Sl4
LIHMxXNIzBvmDanAe1Zubm5RtlGszY1ttdthddr0XrvXJlWqVBaDweH3BwNBv03rCKeSsWgsW2018wadGh5LGkzm2cftbQyJuLm18cNP8VR3DBzHdrNe
zKeiPkPQZtOrlWyuiEOmyXGon/AkDg7vnzEGJyQUA8MHixF9ScARMahb9B3q7up4++Z6uXV3dzm/OEMfntwstxa3p6vVYusWc3kO9zQY6d6+wxHBxkOk
0MDSZuCoJziXqdnd2viRQOF/RAnlepvZYHE4PXq1WqnU6EywConX67M7/W5XotGolJvAcfzgMnl84XDA47RxcXg8mQIW2UY+Egp4TMFM/6BfTwaDPrfN
4rMbtTC2z2LjJWL8FkeAxn84lRYvcLekWywWdYl6fEJhHh62LrYXN5fzq5Pl8nq+WJ5sX67Oe8NJf3+4vzre2ro6P97aXl1hMRfYbRQZTXwg4MkEDAlD
IRIwt+j9NilhJlN+2GQL6QaGQ69UmezOoNWoVpnMFrPZaO8l3aGdSGI3uBNMj3q9wWRxWCrbnDAv2+UoLz5s4gkYIokIPOpo2B/wBbyTvtfrsNpcXp/J
6FKqVTwhh6mnGxQUo5Clitb1q7sbwsUT6vjx/h51f/dwe3lxtTw9O1oc759f7J9dXJzNFjerwfRgenV5fnkwPjy9QV9eY7bOUds3qC00kYRDPYG247ZR
dyvMywJ7kSRYt6kKrFRsM0glXC1XwzVrAlaLw+JwOXyd1cb2aX43uhtNZTOleiqeTGRyxVwigsRPE91JvzuczqfL7kE7k0nm8pnDn74/3C9YHfAGia1Y
MhidBoVFoFDY7Cwv00KaWvrH95irl0/HT683mLen6/vzk5OTyWp/NgeDPT4+HPVGs9mw1yo0O/3+ZHA4PTgc9M/PZ5f3863z88v5/RMa9bC6uzq9Pn1A
X1yjr25XPP0HoY2tkXpZBqke2MBiQbpQbWZzu77yxcYGCosjbjSAe1+ptHvtSqfRH49n414Pclb6Jxer5cZ0uVjM9hpN4LUeAWNr86cfNrohTywe2Q35
CnaT3qqx6GUKm1ArURHOPE8UIp6EfX65u728ubq6vDyaHR0fHAyG3YNBb9judVrt/nj/cFQpFJutTgsy2Y8P2v3ZeHg6O59fnJxNz4/PjmdHq/np6RP+
cfn0cFogcW1iI0/p4EuNCqlaIUtWYEGbwSRZPNnexmGJxM3ZZDYYAtG5WCy37nFSWqB3TWYDU39gyVM2NjdRGz/NT4b7sw14ZkLc3vjxAAxALZEOQQ6V
1qzT+qQmm5Zn15yl93EEKhn/O+T/PF9fXVyeXk8Xw+let9zNdxrlXr3eqhVr9c6oUq71EODB3vSw15yNR0d7R/3jvaPBsNbo9fdms9PV8eLy9ur49ss5
m43R2OkssTAYDDoCliTwywezg3HQ5vSkTnG4s1F3ODvbvLi40er5fZohjPDUM+/ByJiJnCVMKFvb4GNj4+gMOBWbpdSOs9jOpsLhkNcOlkJQ5wxnElaT
ued4oFOJvxH/Sib/+sfPn+5uZ8uzyT6Yzcqg1ivUSqlqqVjtVKrlaiKXL1QroDswPDNotwftcfegMagXi/lGvdBo7o2mx9P56c3d/d1F6JcOm40loGgG
vdFodrAZasuo3HGCJej2Recn8EDm7K5IOpBF1rG8fPE9fIrAqIv5fDZjR+sOaET81sfFdHtVLyZ2HbZcb9ehEfESuWLS51QHHVqfnCAyrh5+A6sdlrv5
6x+/3D3dLeeTvX692i5WYRQKotlLBRivSicgsb1WL9dbnWoFBiKKxWw5Fc4kU3nYt0p9MJ1NV6cX1493rRcZE40Jx8rDw/vPFAqdwTqwNkql9K7PmytO
Hh7RRJdRnMmXyu9Bj9qa2Fz/m3AIDGoYIyE2/sf9enO/lo1H0+UQ8MEpVKnXIiLc7V/ND6f7B7pe0J/uwepvFAad/ttf716uL48P9jv9fKmULSXz6UIl
h0xsIRmKIyHncq1crsPQVjEVDzldXn/I4w/GU7lCa28ygPSS+Wzgv6dNkyGFQqLSGcypgNVm86XhscZev9A5oWBfSFeQoINgu9fRqffA1hrH3OogHCMY
iWtw0tvf7zdqpc5PP01HLQMwDe4/AT+fLzWX8t5InDMnsHnMX4EvVZ/9lcOkE0nPl5d3D2fTRrNaLucy8UQ0loElMVKpWBjGztOZFITpJOPhSCjo0JkM
OoXV7Q6FM1/5P71uI2XRNwVn9zS1TK9Q6Szd5cXWVidWbLQn9ey0eyzCceJf+T/vkO2vkGsEB9SHkdDxeHJwCAsuDLSy3eNucbd0McnaxVKzL5MKOFRg
Bfda/qKfdsIWieV6syvgt3GvK88E4Ij98gvhl9eTvRZQyondWCQUje6ksqlkIoicBqTBHBTSydhOwKlTKYDzJ1cqDYFIvFjv7+8Ddbjj97am8wkdKxEa
zY1iJJV4QJOp2EhoJ1oo1bLDJeT/AMXf7kGCy3iMxJYRBg0SGoUR6n2IXprNjpGiC4ejrmO56kZMZnst71dlCsloyGB0GCzJdjjpfSALgQtuDUTrR6fX
N2cvIzJRrBAwKX99uexWC+nYbhTs6mHQg1gyGYwk49FENJFKprPJ1G7YIJeLhTwkYuXcbY1WNy8Po1rnjcWk/PLzierRJHfFZ3cPNxNvurl66GWT2Vav
fAj5P/54ttruDpAjgTFyKLcGgL8zgCbwkOB4sVjBoh3z2UG/5qkdH/xBeAlpwHTu+nVSRTAcCLk8BjX/iaW3O0OJ/PiazJVpTC6d5HWHr7CKKb/er3r1
fDIWDgW9fq9nJxQMukI7gSA87kqAWYjv2hD+D5fN5ctMofYNiSvlkmX+ZNpvkgvphHTfYbDuTI/ml9WdnThVqlDi69Or01RfrtJ74vk6rOZ7ANo/6iNI
fBjZfT9uAj94ZzAhd5aOQPsTsv3EMuxy+m1Oi57JoeOiEZ/DpFQIiXWOPlwZLH6mKdzZ0c2nLxcXk7z7d49Ixfnr69VRLZfYAXaT3eGMG1VK4DHJNQqT
zReCFyZg2qdEBK8OcdTBHsFaW3S6tyQa5ZdlPmjV8W97VgedxeKznVdvvx9dk/j0dn/VkZ/DCizOSL6xB0t7gNHv763PgpBz9Gaz0Wp14c0V0IHVKaw7
Mp+N2vldm6L8FK9Ew2WnXatl0qhytkzBsPnDJq83fHD0zFD56hdUtUIerCacUurJLllH4ZI+30zLybCPidm8p9CBv1suV4HyrPeqjTmKwuAgxa8gPkoX
PCAHXgwefJFUJYQVjOtW1CK5ywl5r7/88le2xLmzo5QqjO5w2UrgWGx2m90VAosdVsdAShnVCmsEyk4I1kVLpYr1DpChgxk8mVkA8W+X4y6NhH83s1j9
fu9u1ON1GLVSuVhsMHjp1t3qLVloTh7+Ie3LeXz7k+bINHPRDzWl6cmvp51qdtejVqgQIrYMTOsc6NyD2fHx0fVJrzJ6pjM5Arkpss/0vX6UxQNulKPU
sPP0f8okDSqq5o+Q1q/8rfUmtZq9+cO8y7pcsrVWh8vjCUYylQZQmI1yPhld43N8fp8PHtCGwpF4MlusdUfwxHTU71QzYZuUvp3AXM6Hbb+D8/PpfJRQ
y/hChTxWLgwI+h5Jkz5leI7lnj94HPLPZ1WBomGaK3ukQKESTwQdRoNGIYTA55PZ/uERWFBHx9dEBpNB/rxs7D3TFe4uI85Xs0s+1w7zn4MWETb6L0KP
TikzWo8m+0cHTxTSJeEi1Z44GSk64xetyep0ub2hKDyeisfX5WXeEUYB0BFI0Ekhx/jI0XohteNQ0Ror8x8vg7nuMJvWE14mIY9ZbnnsG3f3wruE4Rnf
c8gaOw5dk9vjPxhyGZ8k9mlFJWqImcxkvCYR9RXsdEDLHQyazTosZdDuTZZ3n4g0BnDaPz1Rsk8+9T+RCv8Y5uGJ0aCFFfyYNa4GwKrsOhyJ1sEdfefq
+MKTe9DHdgSLBl+i1Oq0arXRFYqn4MkbLHv13oFgKBgKw7Nw5BpIFUzOjsemppSCESaBbtDPiTzK/ctElu+vbn8j/PI7sBoIX16v2pmAxBMVGhQib7hU
yfcGx4E9U/TNuXLQDmVq7m/Xx0NY8aw4KOey6XQSnqQWCuVafW9+9+V3qiT6pGUTmVLu39NLCd7339bc5VJn+6ISc9qtmUI1QpBGzI+27gtX73TT/T0Z
Qye6ZVBZMuduBvwOWCAQoc/Aay+B0L/yl6oNsBW3qmDhSrFYL0O7O34SiJQn5t5i8fD05Y9ffyf88frzbxQ6FRg+RCLlrya/SSnTmyqDzn7BFl48qem8
0h8h9rPv/ux8UssBIfV5/GCYQmE4UAikCvzf+9Nbknkmmn/HtVm9rH8y08gfwk65bDY8alSK6WS6U9/b0w6ecHSBQmv2hAtH6XKCSqN53mhia6LSGQDd
32vVIH0GLt93AFAyUyg3OntgF5gMWlm/msT5XMof0f7a0thlHp6UxyD/9nYNLJzR/jWJzabTkWpkmi86zxe1PdTM9yrx3/X+GV29R9xhPIT5tVQy5IH3
P612l9Ptcjv1ap0VOK/JYqkxOb5jWqZ5Al4Y1f2PYEAiZ/xzTNIpD5lhTLeSzxQoZVp3eYejcuVIReDWqtEcJZ4Iw9+4hnj3YHl2fracjXqtSiGTiCEX
KSLROGh+tdkdHhwtT08Xh+2UnTNwWLl7KmKFwBdQhxrQAdKvzxeHvXIy85nN57D5fKFYyF1YbAJ51VOoFrJGK3Ff+WDq08PEMzdzumPcSWazKYT/k4ka
VXI5n80RKBy1xnA4v3tS4FDfs2wWlMfsQAu2v3Pj4gIStZQNJpdOj6mmPkL4PzqbL5Kq7K+m44hH73+kqaOTu7cvv/766el6dTjs1EpAhmKxaBwYiNli
tdUbz06u7h63Hq8X3YQWm+w904hipdZoVN1a/n/23vO5sSRb7PyHdr/sl/0o80EraTdCCm1IilU8E/tGM89Mz0x3V1cVCcJ77733IEBYAiAJkAAdCBIk
ARIgAToQ9N57lt88eUFXXdVd3dP9tIqYLEt378m8J0+ec27m7xCnjU43F4rDoWOpWq3SqNV6BUfCuLSaff7ujoGUUX3FMwdcE8zI0USH7N1mX25sPJdt
8n9gE5ZYqjI4fGNbe1PdCU44+EwjI/2mXaz2hPycCc0kzTgmsvRK+ukOb3WiZ4/g/0S6+wvl9fNrxtr82iRDEV98jXxqAY9Nvz3ealSnCiMDzd03g7kx
5MaubB+1kmk0GrV1a7pTsfXOyLT7kNFNOkbCbhMQL24O16qT6RulwWKxIOsu7668mWRbjg3BjoQuqnwVyrpPQ5MyRp+Hu1tOBZ32QMjr9tsNSp3y7dLM
dGXhlB3Jph2sSHn5/VCKQ3/xN0ah3dWhf9nXKlIYXtJE2uzgaKkyMzV7wRSqTMD/yZeq+2G/+R2TeSp2zXyQQFUQOHvz6nR7GXUgR0Auh/OFYnmusX1E
ojI5fD6fRd4peHmWPsz/WShy+7o7HAalkPP+fGepMvReB2UbrBYLX2BYnKl/kFl4Nr5CvL7dEe7RZMPRYrv1dDagFnaOc1Yo7P7+oMdu9Put0WVL8Rmn
NGrNC0QBASvb+tvftkvYSpWIPSaMpi3cr7lyOV6CFuqv6Wju2trDqeGJ2QbvYuzIy7himgbfa+xuX7vbhjxF5mvUgdr0OOxny+fHJkqVuZXNQxKVJZAq
1CoZn7oxYH/viPUOl0/86bHlgU6fDT0A+s3R+lyJixYTtwv1QP7Bz9jumeaJbg+1jbnKRm2N6TxIDEZXanH79cmJkCnUdfDT3nBfXGlVuakxJ//1Wy73
dvWD1t9e/q0t5mv5wx++efYPQ2STK6L9lqYLlVJ9w5PlbGabI9M52mOZsXLjmPZOlBvckL2XRfa0gWhXbzoRdBrkfMYrpEK16SK8xZ6YnJ6ZW948OKcC
sMNktZk0QvJc0hofmqjuvLLSdLxiFo6Oy3h05J1VRQ437G6zms2qciN30TE0MZ8aktv6N1aHmW/WPQ7PbX5I+47Hf6VJhEo1/t46/Tged/XGuu1Wt8SA
vGylPd5LZ76kSL79u067jZGhKHzKb1/IWi3gBwxmlysHQo3FF0vnK8u7rwSnwbdDkzqecVwQTGULpYnB7qBNJ+HQLw8367XKNEZQzs4tre+dtDF4Uihn
6/fY1Jz90WB/sbJ87OmV0hKlgWQH0mMR+8PlwYYMreVeF2y6NcqECbf+tV16ynCk6gYr68Or2+Ocdj9lkNMVarYtt7CmMA23W2W10fhyh9VkDa1ptAKG
NjI4tvvC09L6O7vwRb+v8LxDyaW9nMjQFUI+/dVpLq5RmDzR3pFyY+eUJr5c3+aMupWBE1vfULG+Ml8cSPgsKiHr7cXhZgM2F6LgZb6+uoOUn41mjdMf
iYXbLVLyfM84eihXsgkqs7uE4RUaNHFenxxrfYGg34OPsKpZ4w53avhmXi+4nfhgOTrc3arL2haTahFD0+7K0+XuUl//xKDZqF/YNyolwSgptaTweXoG
s3Ourzqy8b+Pe75VDauYNO633/2JP8U+vFQv3a6XO7TOcDo/Xd85pTDFsnn+Zb7TOyMID44t7u6tz+RTIadeymO8Pj/Ygt21i8hBXN8+OG2j8yRaK3KP
uxMRt5q1NVJd2d2/ZomEzEg5n+5stxsUQs6HixtTMBQJ+Bxm4CdcxjeZak3auO3Vyg/XF1BYMYm8Jb9CLIpP79Gt8Xobk1PzdrnYR4zJfMPDfc3m93Pb
kz3pfFeMH+P2y2JMCumfXjDIbaHO3AbvgrMskb/ZTZs7enLlha1jMpMnZq4dbI+lI2vqeP944+BoY7bQG/GYFELWh5vTva012LwERcEPz8igPjZfNNmd
jPr03KNSfevw/OINnf4mUB3v7wq6zWoxj3FLc0RjsWC702LSaZVMEy9+zg9nus+rhcLo0MDAUK7gCZhVfFnvkbg9v003dfZQ51VkAavVMcywykUs5jUv
0JfJ9D0zf2VLuFPjX3+bbeX+E1Ut0gyvC+mDKruTc73k7h6pLG0cohEVy5kjpemhTNcrc6x3bHl3d21mrC/qs4A5f3d1vA+l+jY2MAAIyS9WW9yhzmQ8
7NHzW6qre8c358fHR4euhanh3mi7XScTsN6wXYlkIgKFj/R6tdheWzvjqZ1KqUYuEHSEYsm+otJpE/KNFX5gYo8hH1jYimlNv/nD32b/lLW7pQL2OX3V
053JDuTmpuTK76jcZ9/Q5c+/+n1ELM5uivrk3lCEe70RHK40tvdJdI5IoWb19A/2p0sMqz+eq62sLpRyqYjPppPzWfRXFydwzAKYvYenrWT4dqPdF4qE
/Q4Nt3UOyX9xurm6tmmtz46hkMRtUok577m+rq5ENOC2mgw6jczZkRhYOHl/xHlzLJo0OjyBxDzHriObVdrtxKnCFG60nQ6Ef0dlf5WZ20vppAJWeaBk
7EymR6ZnT3WOhPAf//5Z/MXzHEfI/o1qX32j7YhFGSerXVON7RctcJxTo2OE492xeJFtcfp7J2dr5dH+rjCSXyHiMN7dXBwfwibQfdilTqaj79cC8sXn
MinYL+dWdg8O9+vzCyvGlbnicCrSbtMiE8rzoeChM+R1mOEIq0umMsUnVqYvJVL+NnLSbVYW26M1jip53RpB++w2jSOZif7118++6imxj/QSHn0/fbmU
jqTylbVrnuY08Cw2szmysXLOZv+L329LDwRmr/difTu7tPOCRGHwREq9vs0JzJPAuUZriw0UxvMDqc4Oj1WvFPOYtFcAMILqkEfHSH4aiytWwiFnm0kr
oj+v1rd2ttfmKtW6ZqNeLmRh4VAJ6bwACh06Qz6HBc6w2uVcnjGaj2+xWexNsUKj03DZ7TLn8FUyKTD1t5A5UvV6/+9IlH+Md+doci71uKpSmKz+JIom
3go1VvS8Uv3Ds9tXaOiKe7ypU45ctTHTMrT+kkwDddCZTd+6vW6n4/CCL9K1A7+oOx5Ck0+vlCAFenN7eQa1H4+OT05b26gMdBWFRm/Qq2Vc8ub0fGNt
rT47NbMg2FmrlYZ7Il6LRkzlB9OpnnjIa0fy69QWkdHoCRV6d29v38xyRSg4Z9+ExVpLyRnjGYutdIFUttbzdy/b/iEWCsWoGa/Jmz/f0jlCqcL8MUNq
dHX0DIwWZnZYLL58Yp7ZUz1hcOYn2OM7JDqTyZNqTDbbc5fXYzWfshlslSOUQNFEJOBF8qskAjYDA4xgJ/TJ6XlrG4XOJAA0KrmQ2bpanFlYXp6vTJXn
6AdbS2jax/02vYzG6+hJ4/OESH80Sn1xdsmfLSWW9vaPRq/KIysC+m6UP7gl64nK6f/mrxhsOnfdn/7jn36XicuzSn9fkm3fnRPpJ876JtevWUKNJ5Ya
nVo/u2UK5NNFent/7fjNdE4184LK4mIEisv1HHkqem2V+YGttAViccjMtLusBrVUyIUTmddw5OLs7ByfMmGwody3Qibm0V42JqZrC4s1kJ97crA2Xxzs
DqF5wWzK3+4w63VKufx4uXThS5nHFxaWo9H/Tv67aG01LA8G59j9L/7qX/6jVqcVzg79to3x99FlXUkntspcozO974WZ9+ZoYf/8TKN2R4dnN46Q/LLF
HDsSKm6fjPerpr8jMbgiOXIGPD4KnK4xDR4x3svMvnBnPBaB1dOoVcCpVwaNArXSL+CAA5kCZ7KQny4V81nU5/XCeKU6jzyMSk1weby9XB7pjXotKg7H
351OgfwWvVYuk8zlMwk3dzs8WSxr5f9B8u//HWnpr5W0mc2tiX/8X77SJ/LUcbq78x+++k14LrlCl6mVG+l8mPG6l871RAaOdy8FzmDvZH1fFpqPrvTI
a7HR5c2JrGexhcrkCaQag8XpakFqqtJKLs4/IHULhOF8QcDntBjVUhE+Pkclk4ljGZgAxBOgwFDAYZK/WyoMlypQ93emytzbXVss5XpjPrQycf09wA9p
dwIDSSos9cQSqaLgKptL9Pz23/6Xf/83qvH/pPj27/53XuwP//pffTtF13VntX/1h2//puNrmWlalfDW5Av2N0bzydZBNT98uMU2e2MjczsD/zpirtoY
I4HB2vJ4pmethckRSdUmmycQpOk1cmFpfmuHLtE72juQdwPldCwmjVwi4D4AjMgUKo0g6Aj4SLFIz5YmM2MlcO8qVTX99nS3Pj3WC/wfcQfm/7RjfpGU
Vx2MRiN9qj7g/4j/81//W7N+4v/l/33n//Z7/W/+1//yX/zultKfZP/td1/9N2sHgzLhCaUsczu6/tgrk9ls3E+PL1zKLf7e8trZO45EajoVOnqK1eGe
7GornStR6pHJD0dYCglPcLw4e8RAAbG7PRTF584sRo1CSvB/aHAQBh/sYTCZgODgwFvNZ/VidqAwOYnkn9EB/2ejNjmQ8FvV0kCqN5UI+YDBJhaxJnir
7Q7KqBb4P21f/4vfOOz7yr/+jf//+Rv+X/3Lv21z2znRkOLf/Kf/+h//mGGKi5xIfid7LXwu0Nvsg4Oxm3LhNUPv65qp710i192ww9KHByeS/pE1EoMv
Velt7kAkxhRxWAO1kfo5U6KzedqDIQAwIeOnVcju+D/49BdGMOEzuoDFan22PDWQHhoplKanKzoOAwVsS+VcT9ChU4V6+3qTEZ8VdjHy3ii5Ux/SBpss
NtkuGfq//+r/9NPJ/yRpfcnR9f7n//Dv/pY/usBh/GObWEL+zfS8TD7uu/5wvs583ys59Qw0OtO5kVfHRn+yMr995nom0ixfim2xlOWytN7G4EtUBrun
IxpjfHi7PJ2d3LrlSJH86IFAvXmH1agFfg7m/8COVnw8DChAGEFAI7c8a1RyqeYLDz2PSb3cx/wfj1Ed7u1NJyNeq162y6dvMhb8O/OL/erudEw6ZLFJ
hVdnPeaDqd9M7P9f//Rf1Uxedc77nTnxNz65VbLjlPT1zm/TJ9zJtLRDGYzYzfFA0hzqGq5tnLQM823TtQuB3nHhooD8YjXyZYKdMebJ68lMfun4PVem
Bf0JBzvaPVh+2C/LJc5t0vH5OMxgIugnL5+t1MYh9zGUL0zqBWz6zfE6wf/RBNPpVCLosWi5Uc6b8lAkrWf7bcpQJCjPRRM+HeemQ7VTKc6z+b9vbWOz
00wFV+L024Uu2a2Ju0nPBgSvti98fKdatuHhRLrLhkCyf2b18DWTyxtOjiwc3Q4URN+QSHyZBrlToXhCxR9PDM5sXzMEcp3Z5Q+Fgn6fy24G/owUKdBD
B+jNw3l0OIX68rv1xelcKtmdHRwZ04k4dPIp5p8EbKoA8H8CThOKJ1lv5numWv6YHO76J7fXpb5dXKqUjQyD8rgxX3/L/MM3K5evPeQgg6k2qWj2k4KA
0R9yvu2YCL5PvqZ79B+sWq5TI7J0Dk0tbJ9/4DCq3V2lyalaVrzygiZUapD+hDoT+Xhndnr19B1bpDba3ACwg1N+WH4MYOJyWEwCIdUsa4+UiUJu+W5j
eXZ8oCfenR3K6cSYX1SfGuoO2hXeZFcyjKIZwLFeTZ8W9MElwbf/YLBaNGhKiVkxkZR5czC7eNXyx2eLM0v8ibmFb2lMyjcORqg+1+O52l3nD7IXO0be
vmaz/v3fV4delXoni/Mbhzd0NvO4sT5X6l5+2WihCxUag80bTHTn0iOlxv41nYtiW6e33e/Hx49NBi1xThGfGr9DSDEZID+VSm5rfb7VWCiPZNET6BvQ
oriFfLpTnxpG8osd0Xgk4LHpFUI2/SqXcFbLbwXf/U6t1yqNBqNBkFaz37+9XNs+PvvmT6uLjVuJ2lP6+vmzr3wCx8RYn1nAkKv0CqXb5VRrbMlt425i
4Voe7J87ZQrC75lvGQzepiE400LjK3XI/Ac7u8cLtZWds9dMvlxvdXl9TX4Rct6B/yMW4WPvLEAWNTuAjA+Sv+X51tpSrTgy0Jfq6VWLuXTyyfbSJPB/
BFbg/7jMGsD57p9b7BvzH2T0DY1aIYcCnqJhLe/924uDg5vLjd2N1bNXLLGp//df/3EuoPKXioWeTpvRYWh3F0Px7nBg6M1tY2+ssnnLUeitg+sfZKbw
eoSnoade0ARKrckGBLLy4sbh+c0HjkhlhBN8bqfTYbOC/BqlAk5Y3gGY7ihe+Ah8a8vznfXG4mxxLD/YPwC03MvDjQW0ANwecowP/J/pQbewf3A1qlmR
bRcUapPFbODnLHI+m3F7+Z7FOD04PKd/4Gq7kRUuhs2RymJjoZhGs8/qjMWT/UOBUWcnvVhce8VgQ8ohFF/hcyZOa5Z/Ren7miHTmG1WoTM2u7F/cvke
ICkmOIPodNhhMyTBNwD2CdEBDp7G+FQqsFtaXj7f2VypLy2gHowMqgbaLo53GpXRVCDbKlGqYeaz314dNKrA/6HdoG+cL3VVKG673cid8pnF8L5eIWfT
6az3TIbIkpoqlqe62vu3LkXoR7xBXyAVjXQV+Y2rSAfj4JguUqvNXn6hVzs4vbS+wvvKMjjc0zX4B7pQWlZEZnYOLt6zxSqtHs5+2uyAX7KYTQS/iOgA
PoV9x4ED9Se1vnyxu7W51lien50Y6pUxFl8+/+b3pcGYnvm360o9enRSFP1cH23VRvs6Mf+Hw3hzOrpkcFvEyz1WnVKnUFmRd6eScMUKnb2rPDM1lUsV
9q9uDxvT/aNwVmV0cra+yXV5RVe8zr4+x4Vjav2oDYUsMlV+5hsSg4M8A9LXvxX8raN29YENJxwIfJHVZkfaYwZ+lFatagKYCBViESg+cIfaoAP7u9tr
y3PlyXxSwI8P56H4TyLSrlbc83/Y9NfnwP8Z7I0EnMD/Yd3GlzT7pVhHfKDd1+6xuqDuqCPc0ZtD4cPw+NT2zc3VxdHyzOLGlZuR6epOhdJzTKmpu7AK
qT+kMC5/rCf7jETnocDL7nSYhP8HOdrKFSCfWI7G32AC/hLBL8L0E6UC438AnkNQ3xjEUow70HK4u7W+PD89mo3qMtrFtdWVenVqtD/V1Rlu8n8UBP/n
cHN5vjyS6Ql5rCatRjJ57lgrD+W7kununp5e9KuvUKtPL80uLG6ev311+erm7F1DTHGGu3p6R2fqO+dUJgr6jHZPONGbL87Mzn2NwkaDxYUcnTBaJAM5
llAkkSmUGp0e8C0gvYXgL+k09w+gCSEjjsJjf66t9SWSf22xNj3an/SpyZeXFycHW6sL5cmxYaheEg40+T8i4BhfnuyuLFbGB1PxiN9pc3yIDMxvr64u
TYwuz47NLey+PVrZ3v5wccPUcXi8RETS2Yv8krHS4j4Fjtbobd5wz8BIsfqnZy9JbW10DepMIJpMwdHDTP86D+hFyia+COg/BL8IKlNrCfzPHT6EmMPg
SaAZ3HpysLu1ulgtjQ70xPxWCYNKPj/c31qpz1dnSmNDmP8TDnicVr0CHHEUS18eAd9oYgSfLewynXVzovMnbvrFleHm9p1rc1PfI+ynOxK54tT07OLK
+j6Fr9AD47ArMzxeWfz6uxYKg8MTSGTAfetK9Q0OjYyMDBfbhFIZLj+tJwpcoz9QDByPv0atJlRIAggOPmFG8RMgk1qO93c2Vhar0+PDma6I320UseiU
m8vTwz00KxbmZiYnJsZG+lOJaNjrtJlRjCFB0RD99RXq9np9cXEBTh/OTo/1BO0qjVZtj+UW5heWVhqN9a2dw5OzKxpXZnJ6ArFUfnpu+dtvv2ulQK4N
xDT6Q53JdP8wnFAbHW0wZCq1mqhlfg9gAvyYwdAESBEEqXsVYmH4UlvLCRJ0A0k6OzmW6+2KdXhsah64Rq+uLk4Od3Z2NleRcZop5vJDqSiKiGBCqNB6
KMDe9+3V6dERZmDAn6O9/b39AyT1BYpUr26pdCZPpLIhc58aKtWWN561tJGpLJ5YpTMg7bC7ker0DY2MFuC0XZUk0JqMRpD0e/wfKGhO0Itk91aUTUBE
yKTTo/3dTaISz9R4LpuOd3gdRrmQ4P+8ur64BMzC/lZjvlorjQ30p3riYT96EFazAc6UoQgaDDKmsYFRgIsi15bD4XJ4Irlca/WGkqA1SxvftbRRGCxu
k07ndHnaA6nMUG5sfLI4XanMPmPIzQ6Hw6Ij8D9N/g/gfzD86o5AA5gDTKDBJhRpz+kxsp6bcK52GRcrGexBEa8boIE4ZsNWivb+zc3F8d7War1WKuSR
o4EmRCjg93lcDgsaIj26PHBqpOj5oiGSwSREKgD8n1h3NjcxPb+2c0yiYHqRUms0210eXyAYjXf3N6WfW1xaJXFUDuTwQBl7pOgK4P8AAEhD4H+U94Pf
BMCxmHj1JZ0dH+7tbm+sw9HgleX5qYnhTE8yEkJxvw3FDWIBwf+Bjry9vTjZR65SZapYyA8CRyEZjzX5Px6X2+u02u1mE/JXkGY4HMD/6ezODI0VK/Pr
B63ACBcAB8Vkdbh8gY5wZ7yrO40ipqlypQYMoO+ofK3dhXRTC1gPqUymVCqR1Cq1Cj+NO+kJ9hi7qfqt5+enR5DXRcO/vrm9td6oloYzvUiyGPBOgP+D
lg54biJkd6ALl6f7O0C6LmFCwegInJJ94P/EY5EobBYB/k83WE409Kv7RydkOosrlKp0RovV7m4PBEOx7lRvJjs0MV2eqc4vNVbWv31B4UgNNrtFr5Eh
FQE0LxwRJBBAgL26s/6wfuEwBsQ/A/rP/t721ub6OtST216tlseGYPMdmEyMMHJiBKRegx6FgI/6TXt1cXywtQZHuJcWFpfv+T/4tH8O4D+jgLpA4XS5
trC4tn8ORBbQHIUaiY80xx+OJxNdmcFhNHFhi8/cYmN1Y2vnRRudJ1drkBIiP58v4AuA5SGBhglAMjheiUIAnDJhEtQ9JP7JCXAg8Bl5KCO7uVGfLo2O
DA3g/UKJzug9/8dmQX1QSID3S3/35vbm+ppAHx3tbiyvPOX/zM1Vq4uNFXS5w5NLwNCwuXwhsKMsNqcvEIoluqE2a24U6l/V5mqL9eXVDTR2L9qoTA5m
MxL0HC4BAQImCfCYYOHiwwFCNhIeJ4Ka2rMPVQF2NtEM3lhdbVRnpicLuSE4bI35P6FgJBoJBQM+D4CYcCQKqQDux/yfrS1kaJEbuI6pB9u7+wfH51dk
Khp6oBfBEVcYe18HmrTp7DBarkbGJoql2bmFxQWAAG0AKuFFaxv8BDJhmLCKGZ+YAgT94N/RYxnY7Wkjkc7PMT5nD7MVYCNZY3EBDV1lujiezw0hLQJc
C8H/iT/i/5h0QDpRqjD/hwP8n+sm/+f4+BizP07Ozs9h4BlMgDSLZAqNFkmPJnQ40tndk+5FCxY+Pz01Pb9QX1mur6ytbcAg7h6+bGkl8DnUZoB+h7uF
7tw7nXDOspV0gW+IbP/uDozYBlAs5udnqzPl0sRoHsr1wG4DoCd8jv+jQHZCCGk9OoVMpVDJNzfkNjIFo4CokJ3h8tDIgzcJIBdXIAzlu6A44eBQbiSP
S9FUa/NLS3U4ALGF8XeHL1+2tpJwipBCJUBGdBytQ6iLnR3IH7a1kWCQ0J8jeCUDQAtAcaw2lhbnZyto/CfBuOQJegCcsh8dGUQKhZ5GVyIaCvrbkf1r
8n8wlpYPbCQOERQ18U9cHvC9kbXX6I1mq8MNycDOJDJSUDwN8xTyhcmpytR0Bc3fpTqewXto+T46aUGtlURqIxP0HAKHhNE/eNxJF2eQQ4f3AEdH+/t7
Oztg/FdX19ZWGigGm69VysXJibExZEwGnvJ/hjH/pyeZ6Hzg/1iNaqVS8WDa7hqyICA8sJesBEIn0hlPdPWk+/oxegDOzY9OFIsltHiBCVqYr0MPdg8O
Dk7OWpFdQX9BI2EGEHE0FzQe5AYlRR4LAGj2YOJubQHSYnVleWlhYXFudnqyODExOoLpDwT/Z/KO/zM0ONAP4Io7/k+gHc0IK1oiCP8crfAKwsWSyJo+
vAUNvae9IxwFmAtA64A+g8/7Q93a0lQRkysqVdj2t7mDESFQUxMU4+j07Kz17Owc+DkXaNjPL/F0PQR7Dw3mC8i/DVtwl+uN5aUlJH2lDBu7i+PjBP9n
uMn/mQD+D8ZZEPyf7gf+TxB6YYdQA2I98NYNJovF7kTNBQCgjlAEBfBdXV1E+THg5wwCqADZH3gAUFa2PF2uLixvbAPcBOkDkKQOkQ+IOnCOyT8Y/ANj
Dtwc9JD29/DQo7YFPJGVer2+uITEnwf41XSpiLfXYwBT/9DwCBAFAIRyz//J9CE1euD/dEYjaF63+zxeoP94YfspUphgMBgKhiLRWGdnHGo2YuHTPSng
AKFnMDQ8hgEKUEYQyV+Zma3NY44gEg/7soD9OTnG2B+C8Aaf3m9SdABJQzBcVldAcxrLYHsW52ozuOLlJHYNRpERHRzCoQUe+6GhEYIGks3csVuamzOR
dY1EAFeEehIOIxc7FI2B3MiJSABaB2k+Un3Yl4h/qBdgOiMApQCWQxE8INgqDJteV4AAhMz5HsGSQp7ZXpNNB7/RX8T/tmC1Wifkb6ysgOqjFXR+DuBp
zWKjE+NjoC5o0g5hUgX8dxAPP/zKZnAn0rBfHnqQIPT7vnV1g76gr3ShEe9Jp9KYHQWnHAZAAbMDuTzyjQA1MQk6VJ6ZgSmA7OjaOsgFVCiQbn0D0HBN
72Brc2sN44HA2VlfgymLxr0BLJd5WPRrxP4UgOhAHyaQczaCKWQw6sNYdQbQ3TMZAv+TwQAUgiQFut2dgt2yBJUG9yuVIphR+OQNQJewPcMXw0QROAwC
/KVSEalQBXkS84CUqdeXMTenAegZ5FNuYGgOBhcRFKOdJnYJLVf1OsEtmpubr2Hpp/GpjBLB/5l8xP/B2BMg5/RjAE1TgdLNHb64pQkGDQEHwkQagu2S
BfTLwAAuHZ6DIzh5IM+MYnoJYGemy2U4CIJ0qDoHUJnaPJIJU4CWQTWALwhYJpio65h2tQYqQwiPv7OGfq42S5xxmEajgdo4QfrAc6DJ/+kfyBLHl7KE
+gP3B5QHYGpIOXDD6CL8LVhRBkDZMO5lcBDODw0S3UGfGEJ2DVSnBLtoAVcFlbmxHargAxa4bDEy5nDIAjOZlpeXADAGmLE6SL6AZuvC0iJoDfp2+F0B
/A8ckgG2yxgGtYw08T8DGLoEo9uLhrSJh0oT2tKDhx7wS72ErhAHtHA57HtYDehaFv4FxcMzOAMHlcA+D+eJw0UYvYJrdeMDCqDH1eosccylOguIolmc
JZjF5B/4CH0NV8TGxaWR1UHDPgELLfoDeBUAyowSJE88kACPwoSopuo3MVe9xKealB/M9hkmGnIAM5m7U2cDGH6VzwELCZN3kPxADMI3GcPkF0yXmcBE
r+km4ueuTPr0FNCJgPUDDwk6CIiuKQy5Is4mYZIOgGcI5kyhSYzJ5+6YPkAnIsBKoM5YQ5oYL+JIHAiP5+YQQR0cAvIPYIPgQwCY5ZqgmiaaBj/ffL6A
QYK4TTTZQAQHp0m+wSQlIB8VHh0Cg3/gUsSJjPufIfpAsH8KhSYfBwNVCcYPwTLCrclQAiExaAn3EvcU8+LgB/J3rBzgBo3cYXYeaDsEzOeOyDN2jwq6
/1+hcAfiue800Q2MBMI0ocJDw11rdvnuQ0Kb7n72bkaPEtLlm1MED2MTbJS/g/t81O4+Q3x7rjkW8BkStLZfpZHuWlvbr3oDvKXhF74LXA472+CHk3/x
yxPXw9cl4dv8EtckwjaiUchYcCx+26/zBPCDJa4PH/35F6QQgQ7xer455mh4fqnLf/8BNC9+//sXvgP8Rrf45OVJH8+Rz7b7p9vcudPW9kRm0v1fv7Ds
93+RPhKfEOleursPn/zU9/v2qbF59M/P1Pgf6wWp7aPBId3L1fws6eMn8pnHeNcJEunj6/8a2vnp6xPDTfo5A0a66wS+CunhEfzE4Sb/1AmAf5PvP/55
0j9RqV9tuH9gKjSH8IcXs4/U/zNiftwD0q+h+Z/WgB8b+/t58cOd/DMeAZn8Z8yFH1Ud/B2P7A3p++NL+oLn+CtMheZNP/nQSU8s1b1dIn3ptX7ecyDf
J+W+3NP6ntiPFOKJvW97bClJnzFFv4z85C+X/yPRSXc6da81baTH/3+0pn1/9f4ZHSD//OG/s5tNJbkz4k8X2Ker7f3aTPqUxv25M+BniI8lbPuepD/g
+JCeek4PiyDpx8f/pxqaH/7+JwP8heJ/9Fwepsed+KQfHd4vXgB+7PtJ35uhf05r+9G47vvywGsdoigDjdjz8+g7fnQyPBL/F+rCj8ald8KQcVxFa75I
etKg/si94F8w/KQ2UtsvKn7rF8xgyidFf9QJyl0Hvsx6/uLyf/5RkMmUH5b9cRd+OAHx5IH/gvJ/XoeQRNQvkh63+1MZ5Ccx1lPH8tfoAulzJpD85cIT
D4H8JS70w1z+ZWbyRybn4SMq/Sc36heJ/4Pq9ZME/wEL9FMHn2jkz4UFpM8t23+uwXz6iYcrU+k/q1F/ZPzJ5I/dvp8lPfkzs+zuCxQa/We2H5wE5Ls9
CcQBoObNPrImpNaH9gnx6XBegkp56H7b9x0hKv3nNxrlh1d0CoXBhs3fdKKazyfGv/V77ZH4TKJiLGwnubsT6fH6/ueNPl6RP6nYTfnR4BM1g6GSFQuW
je9r0MeC3/8PXYJ5X/IWHxp6OjyEc45GhUr7eT2A7VgfrbjkJ/4FhcIkKgZzie181McdaP1ku/savhiLzebci89iUD7lo6Db0H6W/DSMX2/aAMLVo0LZ
xLt0LjQW51HjcuiUZuL+c9I/7gUWn6hERuxHYtCejD9sk8E3gyw47Sf3gfbIstzn0Gn3DivuBZ3ztLFxDbS2H5OeGP021iPdIU4QkR/y3o9u09TUn9gB
LD/YBSqNSns85g8XpuGpey88+k2/U6AvkJ91Lz2reXalaa7J+LXDw13IzdOZtJ+qPve+Ku0zHWCwnw4/h/mF8iM/k/lIfEJ+fEsy7CH8tPxfKDjjvgP3
hpf2tAOP5Wc/Fh8pUNOE/uj4E/I/Eh9uguSHowd3Cn8vP6gBIf7dEaPPCv/wdWR96E/lp31ffvYjDYK52NT/78nfQrRHPaA/lR/fg3r/2uqR+DRYWCjE
IsBg/HAHnnz9XuFoPyQ/+1581BiUR8NPgl+PetIG497a0tQf2vfFv18ryY/Fp3M50IMn4n2mA0+/3hSfx6U+7cDDpalMQv6mGWczYQEg5L8bbNIjnYHP
Nr9CItFYrI/Fp7Z9Qn46S8CjE/IzGD/SgU99ncHnf/QEaI87wGpaQawN2BEihryltfW+A4+ewf1/SRTWI8NJezz8JNIT+Tl8Dlz2I/E/1YFPfpnJ4zE+
Kz8aHVwQk+gEA/txJMqn1tvvNXJzG+3d4V186rLpwVEe3YCOrNqXyf/przM4nEfy0z6Sn8YgdAB0uemGkqif8Dfb8Ie4mEqzM21EAU3Gw8Up9+4z5ZH4
xIk0JD+D8SMd+Iz8j2/xPflxNUy8FbkpPYXykZfQ9IewHmFDQr4zQI8HH9tO7HuSyY/kxxIQl/258tMf3YPYtPukUZslPSn37WPx29oIt4/U2kaECc2v
kmnNkaHei38X9FIei/9Z+Rk/LD/jiRv9WfnJRFnS78v/OL6i4J35WH7y/Tdgx/7uMk8iRspj8ZvyMxg/0gHGz5b/zlMi38sPsqOZcJfuw3I3x59MfuRE
UJoqiQNtylP572/+y8pP+7T8ZGKVhPkLQ4uUhka7j2AJ+UlN+VsePSFyc8FrKn4zZ0J54i1/Vn+eduCXlZ/UCvI3Q53m+JOJILm17RPh8JOI/amv+TPl
p/80+e/1h9Tyefnxhy2fCOef5tw+JT+D8SMd+Jnyf5xFwfKDwW8GHjjUbOo/sW+opfUHOwAJhye+MkE3YdB/uAOMnyl/c11qVvoCwVta24j5S8j7MP5N
UYHQT/q4B09eoXxCfhr9Mx1g/Pnyw8Bi+YmVqgVO0oB1IfY5gdYQ8rfeyX/vCD28gSL/iPyfFPEH20+QHwt7l/zB8hOv6mDM25rzAuw/8dILjf+9Q0S+
k59Gofyg/vxk8Rn0L+oA9e5IylP5Wx82MZGb73TQ/MUmErSH0CWQv/V7uws+KT/tz5Sf/nn5SUSocv8irrUFrM+D60MmPZYfRzDk+xTR0x2Zn5WfSv+1
5Kfc+ZZ3Cc9mpAKzgoTnAbm5VwhPk7vs251T95BwpDy4n6Sn8pPJVPqfLf8nOwB+W1PoBzefiLHQbxIxSQldIj2OJu9Ti8gy3XWAQr5/K0h+mippiv+r
yE+lkEitH6U6iRjxYZV6iGEevudOfR7kf/Tm7tMvKxh/nvyf1iB8ZpL0JDV7n24g/n2Qn5i38E9bC4kI5UmP5Cc9kp/2zyd/axvpqSfzsfwfde4hrm/B
M6Kt7ftvkD4lP+NXk7/1e/LfZ3taHnXgowzW/bLR1vzx+z1PVNo/m/wYNUJYnE/I/5Cz+oGMHOnxjL4Pfn95+R8FvE/TWfcHKZ9O4vvhb/mRRO6TNzKU
uwzTny3+U/+B/v3w69HOdKLdrb9PE4efGu2HDx5sL+nhHcPj3MPPFv8j/+dRGvoTPWj2gvwlqeePs0P4XC+F8rHkdwP3M6X/sviLSv24D+S2L5O87S7c
/95LBdqfrTk/JX78RB9+vAttlEff//H16L+C/D/cg089BtLnX3tRPic7nf5LrLufz4/SfmIn7uYDsT43T67/NOF/qeH/oh58ohOfbV8k+y87/F/YhR/t
xo8p/K8q/hd34Qvbj72M+xXE/yX7Qf915P8pGyR+PeF/gYXr1+zC/0/E/1l9+NJ30f9M4v/EHnz5Vf/55P/irvzEi/2zS/9DffhZl/ofIf7Hrvef1f7H
Cf9Ltf95JX/8FpT+P6nsn97fQ/+fT/S/tL+0v7S/tL+0v7S/tL+0TzeA8vVmsv0DwPkrTBSnyrNQ3359a/fg+Ozy+tWb90SlDrx7kf7h3Zvb64vTo73t
jdXlxbnZMpD2RoYxGxNwwt1dUOM12STRAYHO7fZ4fQAxDIYj0U6ofJwZyBVKs0vr+xfvWAKpymB1ev3BEGAQfS6rQSXlM1+fbC1Vxof7umLBdo8Tyj9g
fLlGo9XpMBjcYrHa7HaHw+lyOVxuL7o8ukAkGo2h1hlPJHGJ2fxkZWFt7/wtkyuUyoEKKRFw6FcHq9WJoVQs4LaZdERNDAGfhwHJAJsVisQAIFdrCH63
xWZ3ur3tgWAk1pkAdicwDwGkB3A0wF3lRvJj4wAAnCoVJ8Zyg31AtnbboNyPWEg0zH0lCMzoFjw+ny/At8FgUIvd/YjwCJfHkhfQYyiXp0sTBSAYDmCU
bU9XAhejgmpgUhGfkBaIvgTMutkD/t3toOy2xmBxOD2+dj8a/GhnogvLji4/XsK8y0ajPl8tg+QFKM+LEe9eh1kjE3BYLDYXs3cF96x7TDXl4jtgeDab
K5SpjTarqx1dPAYlufuy/QAtnsSYsdmlzaPzi9P9zdXl+kJtejyX7YlH0OVxadkPHxgY740J6Eit3r99/frNuw/05i2AUMxm0hkckVJvcQeiSPJUOoOG
ZXx8crq6vLl3eHx284HN43MZN0c7mxtr9VppdDCdwNdXChivb998gFgDaeur25ub66uLs9PT88ubV28/0HHNInRj5vvbK6iba/cFo8ne/qGRicpCvbH9
Rt5RvBBbOhKp7rBdcjbmlbw5PtzfXKpM5AfSyVjI79AK6bc3r968eX17dX5yBOzkvb3d7a3t3f2jk/PL69tXr99Ae3V9dnT6XqizegKRrv7R4nRt9UwU
3nPU5V1L78Q6i92qE10W3a+7mAM6xsn63FRhOJPqiofdWv67m5tXr24uTw92NlYwLK9eX1rExea3CXTkBrBuD/d3ds45KoXJFYhnRkvlJe6w6baX2T55
yJJqzTaH3aKTMNb71HPy5IpmvzY5lMbV5Gwy+vnpxdX11dnh9upitQLwUNA1oGAvLMxVy0jpCpPTtaWV1eWF5ROOzOSNpoYKxXWbhLnkWRHawqmBkQKh
8pOj2ZiFOcIxuzo286loMNjR0W6V0klQm47NJL/YXJqZHB0B2OHY6FhhsgjVttOJaDTRtyO4XVmoTk2tfbCG0yPTtdp+NBrVrymC2fHpmdnZam1uYWl5
dX1ra6M+GROmJtLBWnc0jOZ42K0WCmRmT2t1K+CtkerF4WwfMl9QOjk7MJjtiXisJptHHTxeUgcHC+RTobMzOzZTPw4mBwK3lmR+erY6C5zEyuzc4srW
/vHZ2WFjUN2bdcoHIgGfvwM9X5X5a6UipnBx/O6KcGE41RkOQwkZMATtbrNaJh/J+kI7VV3PaGBWLdU5gqnChlrqsZ/pOtL5yVJpYgygeWiSVaFC9PHB
asG1zT4Z3piqLu+0tpGef6t+wczmtR2GFfpk6ptczGs1GtRiNoPJ5guFPBY7sXzr1/e2X9lT7mGP1D3Uok6uypcmY7cqZyQ1mBsexPRYNB8K5fnG2spc
zv0mVK7Tlkl8pdHu8ToNedoiuary2tkRi0PzW49KwHx/c7CyML+4und8fCLsPU9lhZp3abrdMGgNtQxpC290gWAfPbEvcXRmh4cH+pCpQXa6P1+qLS3X
cs4tWZ9GjOa61eFwuNr9vm+5pZw4NNDfQaEqvUwDZa06NVnI9ff19o9O1XjpkKNLbFfu+o+M9nr+2WCfsXDMcwgd9o1Olm9wulqZHOlPd3ens7nJ2uru
/vq4ZexgZrI4NoFmQa04tfzsudzVuij1dEZtbcIeUousketLp7o7O7zeQDQ1OLgQEb7SSk97WYHpenu3hsRe4JvC/htPoqtbk99ubd1vVApDWbTITNbW
T98x6Xu9zIxD7zEzjkW0/aVlEpvH5E/3UxVGHW+mreMFjzuR7Ort6w677MGuZDySok8brxibw4bCyt7phMBAN7w1R8OcNYNLzu8ji+Ui5sV6dXI0P1as
rZ0xREqVcC+uHtvgvBuS6Piv9w5ZclUpIhIMbrYeVqz+WX5EGLeFBsuzY6lkYetsvW86br/MDvhkc4wPr9kH4TauXxzKvRrwNLYGwy/07X6rnHWxMV+Z
rsytHiHz4fLZRWvDDE28g9HlUnJevZMYjJ4oz9CicVhF/YHo2rjLY+jZEum1SpEoxWAPXfT0Gd/RZ9yr79kal2B1TpsxDy3GTgYolHqnKJztDZkljLOt
xlJ9bf+arbBHuqJmxlomMjGk2QoZxWyexm7Tp4ptNanLw7M9XycvuCrKaGrhimt1ihIibX3JHXPJNWvavl11T9qYaQvXYgvnYvvw7pp0SNM1MpRwqnjv
zva2t/fP3nJVrs50l0t4zrjerGXfdzlVQqnF5zapI5Itd2XOYt3oqgRNr97y+vzZA3uAxS8sOYyMg/NT7thb75m3v3duUTd0PnrOluldl7OxEVVsINvp
1olZr8+Pj8+uP/AUtmAi5hDdnL6SvHdv9XcY5SpXyG/TcBeT8yrDwpFF0qWoSMz22Mkb59ZZ2FhedphE6YkDI29IsSRtXx974ZrmLrFlBsPxuTHaL/LG
EyGXXsalv766vH5N50oNLr/XyLs+3l8dNR2OxR0afXss5NRzU5HcMu3y7NWOlsPsm13YFIoSrxlJkcd7erGdqXCWXi8nZUvdHV0LlhX5gVjvdFzfuLp7
2WZ/yO80KgRs+lu03jE4YrXZblGyzvZ3GnnzZaXPb7IEExGPkZsw8YXRwnBIM3nB0Nh82Rth7+1rf3WiX+rodWcYRbQ6GkYLgWBed2y4Vtn8vneMXGWA
oXUH/G6zRsJjocWPzuSKFDqjVkI/3N5cHrW9q+djTke4K+oxsEPCnvAbvXDCcLl7HVC7d/uZXasL6qSBm6f1JSvc3GFptkMkGQv06N7Y3uk9kSBLLWFN
MtROv99j1clFPDbyB9g8kVytUQje7a2uLI46WTvTab832hXz6Og+lqKg6Qtc9fhGp8bYVqm4JHObt4JOViftxQuWu03fNmumC/IGp47tZpj8iZh0rOFd
Zqkd7X6PDfmAQh4cc+Ihx00h5b3dRR7EiJt/tjgcDXR2RV2qKytdru+cGbWzjtnsS2VnKHLrH0op3ryfED0jMURdxklH4za9GGbxNAo/09zR3eOW28eO
+Vpne7sHmO1iAXhMfKFEKhVx3x3Uq9NDbtHtWiEZiiVCdtmhgYHcQ5uOtd4fdmj9I8N5dmJ+JqDWMAqZf/jqmdNcj2+VOGZJqziciDHNwZ7+vtToGk1i
dPl8Lii6ARUGkKckFEvEAs7707VaKesSvdmc7EKuns8k2jVpbuSv1votjDEDde+KzWR7VsXys+J4n8vqDSQouz5NObUs9Ncsxtf9DIM/2V+orF1xlWan
x+2wguOK6yhBfQchj/3hcm+5nLELXm1Oxt0ul0XJ2QwsiufTltP2DXWG8+03O+vfMP3VzanedNLrzrZoUyQk6Cin+03Hrjve4Bo8oVRp45ot1SF3EarF
6aHaHfDgcZ0dFv32ZLOasXCuNktdHrtVL2MfT7aLr+qD1uPAlirDzHvkXJFzcGZ2iSTyrrgODF1Thzzr4Jmme4mueScxt0fig/VbrlRtsNgddqj6otOg
G0gJ35vDor86265lbPxX+wv5nmjAZVIJP+xVR7p8GsZckFPQbndpaLubJ0xloET3NtT9O2y1t3f2QmTtzFW3neH00Ghx6YonV0N5CTtc36iHGxBgfh6H
+eHmZLM21KETfDhZqxVHsl0Rn1UjZr8+XC5mOvScndGwUcx694GrdHaXL6Te/vlznsbTNbZ0whAo9JnR6fnGzi1fCQGBxYrrWeFyXErUA1xSkvHm8mhz
YaK3w6Lg0a8Ptxpz5fHBnojXqpUJWK9P1quFTCLU7vH4Iz1DpeUTptQczEytX7IkOrsvnJyeX9k+es1TmqDMFC4ZBNWatFBuDQUnAjTR3t+cH+2s1sYz
UY8J6jC/f3VxiBzSsf7uqB+iGJUMaTOeLgKJUo/ckbGFg/d8pckTSvYNjSFv+fQW3ctqQ8OOwic91MPBxcTQ8EBJ1fevLs+OD3dXq+P9yRCafCh0EfFY
by/2Vuenx0cGUVwQj4aDHQGI4Dq7kTO1dkLnK0zuUFd2ZKI8t7V/cvWWJVLq9HBRlYoovaMghOew0Cp3fXF2cnywVa+MDaaT0Q6f22ExqGVCLhq3k/3t
9QbUcQcMcWm6UqtvHN0wBXK9IxDvHR5HXujqzsHJxSs6m48rgOBKJtAkuBYjm8l4/wa54afHh3sby7WpQm6gL92d7Ix0eJ0W3BE+evrQv6PDw6Pj04ub
d0yuWKm3+yJd2dz4dHWxsb6JbnB+86YZehDhGb8Z89A/vH19c3Vxenywu7VWn6sUx0cBSD2QQWMS6YDQ9GH00fiDPVFojHZvMJ7KDo9NTs/O11chkj48
ubh+jWMP5sMhTAh6XqGrn50c7e9urTcWazNTBD8a+Y9DyKCgeC/cgcwJTBcYVbVGZzDbXL5gLJnKDI6MTU6hKG5pEcXq23uHp+dXNyjyePvuPWrv3r6F
wAdqgkCBlr2dzfUVZEJnpksEVbkwhmP2TC/ElLj8gAcaiqM7QtF4sqc3OziM4triFPKSawtLjbVNdIfj0/OLy6ura9Suri4vL6AWwjHUXtne2lhbqUPp
gPJUcZJgR2PsNZEVaNLpAaTf1Y2DZyggAcUXJtETn62Cp7+yBqUj9g8Oj46OiUZUKoDAanMdiissztdmMdh/AqTP41I5gKPub6LkCQo1ZlDnMC0a4OSY
4w2xBIqeGsCE39gEej1uW5jAD/R9dPGF+VoVXX4auPt318/dwawHBwkmN6YmA0oZ+M0TEwRmG9POq+gecyh6WoQaCvVmg3IKQGfHWHyIOYArD0h5YoA+
YjQ3wdgEAhrw18U7oDoRn8GN4F6PGvGZCo7epjHOG3jemOgNxbw+2fDXivjbmmRwr6/dDwkIyM7gxEmmfyg3ioL48uwcCojRg3n23fPnz1+8eIH+/m5n
a2O1sQSqVBwfG0EzoRepaTwWAQPhb4cqUh43ai6XC/5xI53C5dBw1gZyNrhkVyiWTPePTM4sbb5oo0NJKY0e2z0DWjeFHHrbi/X5qdH+nljQ67QaofgT
MrR4MRLihAeyATJck0mphIpkKrUWCn1AsUFc79HucLpQqNaBjFVmeLy8sP68hQzlxJgMqJO7PFMY6Im2O80wce8KAt+9P8cTFCcgoOIQupFMrlBptFC/
xe5wufEc8cKAIVsIGasIFLeIJ0CtcSmtaMjvcYDhkSC7zWI+mu1Pzw3hr2BzAYV58NjYHE43cXU/kjzZAzx+NHeSMLYhGFyft1nIVSUD74tOv8tkNItx
EldnEud0oUNQHp6oUQeZLKsdXd8HogcjcVyCZgTI4iNDyApAqSokutdltxh1KqkAwBBQfodJVPy5K7qN6+kQJgyXsabS2QKJQqExgPBoyJHxQOOR6E7h
KgiDaN1cbtRr5eLE+FiuH2qgu8BcSgUsKuniEldJIqonkttIyE6dnJ5ftpGJW8ANqGQSiUwHD9YCdWwDwXC8G6pBDIxMVOYWl9e2j0gU9EA3l8DsTIxk
u6MBj92kV8v4dNLJycUNbEi8vkT2DyzJ3s729g5kjZq3ANLN5dHeAYkh0Jjsbj+MeCY3UZqeP+Q7h3c4WlcwGvbqORsZM/ugUV+cnYBkZIcXGWONmNl2
doYMIVpV0LKA60iADalDumJn//Do5PTs/BxZx+O9za0zplhtsnuCib7B3PjMFtu3Zq6KozOXPIXOoJOz93Lm41BbUtq6OlMY7E1Gg36v0yhj3V5e39xc
nh1CTdi5Ki4vUClXZmrzi/Xl5Qa+F1pVdrbWVveoIpHG4g4m+0dGy4w+7VkXzT26RRMqtAaTUafgtc3FJUVBcFbSGB/ojnT42z0OvYh2fnHz+s2ry6Pt
lYWZUpOyPwbmHhmR4sRYfiRfKM0uNhpLtYVdukjn6EhmhvOLJiFtzrnEMwUSvf1gv5GVHM4m/VpyH1Vjci1mou0w9Z0mCZPKQJonFbLIh6vVyTxUzoAC
COhn8iODfV3RcCTRt8m5Xl9enKmsvjEFugYny+UtNJ20yzJ/bx7Sh0iSygysDEsLlWE/OzoU903HAj40OfxOrUxpDsfI8zvBwCZ7ZyafTeMyNEmoz5JK
BN1Ws8PC1pYyDFM8R7sSOGOZ0crSUTDR336FPlMsQ6EGKPQwPTNXX93c2Vmf7ZF0dlukfR1eyPC4LPYoVa/uxPmfWfn+ZCYeDPi9DgvScrfHYdIo1Gmf
QjPazbRHDXm9wuKNZUs7OrnXfqoNpHLjxckC6jLq7shYaXZpdWNztTZgrtP2hrZnFzdOKAwGjREgcwZHtQH9Cn0y3VpNB6xIa3kMKho2PnJqBIHhOSXT
Lp8ROZVRmy46SdanNpWNUuetyhlODQxj1wAtpelsDrlfC3OlXsuZd2KRsUmRGJz+cCwSmGGt0uaI/I/L+F3cKGK+Od9Zqs7ONXaOz2/Ynhmb6wVt3v4n
iSCiSTFHdeNvdYFQlpk8kDrj2RzyoXpgue7uGypMV2vTWfOyqEcjU2rNDuQhdHQmu14KZ8YkoYGBIJWuCWo6uHvzUxOjg5l0uh+NtMCjE5tf8sgjiimB
vJClFDOG0UOeQ+Bw7iY5/uFKbWZyJJvq6uruHRgrL65v1nOG3H6tVBqbYJxuLpSr2ySKrp3ckHvjnQ6KJENluU4nB9AqE+vweDs6M2OpjP5llfayYPla
kx4zxb00do1nDLVfexI9ffrxvTbSQQM5mhlkgMYqy/vXVPJ6Nz3j1LtN9CPI/6xQBFKBZC5HV5mNwnlqlKTU1zPIJ+mJuO0d8O4i9nWCXf6q38UI5soL
aV47U3drDAXZqwaXQjxElSklrIv16sRILj9eWT6g8qQy7kZEPbbGej0g1vFvdw45Kv1cl1yS32s7m3eFlyT9+uH22PBMbbw3ObZ+vD44axZVXC5JS/fX
a43nc2EOzycIDFwPeFa2hxOtpo6ATcE+X5+bLk3N1HduuUqL08irDzLUMT8t4VKwr99KTZZAl9hKNnicspFo93450OnM7Ih0aimP101n5V67XNzFPyTE
Q41nDDltZ0uX0mdmw8eDVOpqShobyITNYvrJxtL8wvLWKV1sao/4tZTl3nBhQLUeQprC1Todpv5Z2rKy3S9yt+5TF71L2lj37BFVKmdEhJp6Q22SUhk5
lqdAs7XrxhnBckd5j2sd3t9Ujel7RocTThX39fH2+vrWwRVTaunoDFs4h7SLtZneN0mHki+2tHssurjyyD/fcLr2eipB67u33JQrXhHIn7FGF+xG0tRM
5XmsoZiSesMr26bMXnabypdbLxa7xzWdA9lOl1bIuD7e3zs4vWWKDZ6g38g53b8UvXasZ/wGqdIZ8tu1/Ebvit66cmYWxxVVidka3DyQDYzrVaUlu1Hk
j0/xX3ZQs2T1fLnNW6BNkXly+cqOOTkk9sYTQYdOwqZenR6fnJMZApXZYVUyDrc3F4d0O/mYTaXxRoNOPS/dOb7BuDo+X1EwGb3lmXkGwzbzlYXt8pxc
HAyPtY6s5t2siWg8t2Wf5dVZUr12a9/dm2Gb/cF2ux5Ndsr15eUVhcGVavQaEXlrtVHr1x2XUl69oT0Wchm4CYtIHB3NOHnp5Ra50RJYoXkqFeVoISt1
DUfyrDEajSIOZlLZsn5VusVXW02HpJHqIEPravc5jEoRBy2ft2RkUERypZTTurq4MNtvuJ4fClstgc6wS88KiXrDrzTMcMvwYEnDFve1tzgySVq7njvG
GBlY4I0cV6Zl//RyvHtId6g+EBtcdpJEwirSVXav12nWSPlsqBtPAw9DImAe12dny/1m+vpkt8cZjIddGrqPrS6oeqzDNKrDY/rv3/5ja4YqoOccDnaC
2drG8VAt9Fne714MOfwasv6lzOLzcIYa3jpTZUPXt2jlIi4LavYx2TyBgEs7XkKBS9bGPqz1B73heMihuLTSlbpYuY/725Fv/jT4eyrTuK1x6Cgnb4uy
FjpXknIsBHfOOophoUwlsLTIrf4Ok8Q+esTV2D0ep0WnEEPgCy+0uDwui3rSmB4fTdt45/WRWHso1mGVHBgYVp3KqqFUutv1ArnNnaa60gmDXMuZnfj6
2UuvY2/gco5rUdDVHQFPi9wW6Ix35VepIp3d7bKbdUoUeHKBFwS0Hib1bKM6keuy8C8bozGvL+A2CLeN6gvp5Uq/hVG0c84vKFSer0Zjbk7NjMbCqb4h
xmHItjayIwstWrV7kRdikzfWX1q54MgNNgdO/8glQlz/GCBMDMrF7vLMaNLIPq3nglar3SRnrfvnhNUe07Fv0zChprVdX5AlwdJScXBkKJmcpluyZGt7
YJQVv/Q0TK6xVqHaHBhuXCBfxWiFYvV6jRJH70SFZTqFdLi5OJnQUHcXhoNWs0krYR6Me4TnC1nzQfuWZkQ4l3ToTOHRuaVtuiK05dk3JCZ3WIbUFrpn
i3CbLtFbHNGpU5ZIoTWaLVAJFaeXcC1PuD617WRnuZjU0Q8bU9lY0OcwKPhvtipDCY+KNhtgj+n2Unrmyd45S9VRonvqyt51htweH99iqjzJ3IzaFkDh
xPguUwzVUU2QPoFMRPMG+PrXx9v1Uq9bwb7ZXSoXhnrjQbdZJWTe7C6Mp9u1rM2RoEHIeP2WLbcnSidiV+/MAVNm7khP1F9Q2aJQV39+srrDEDeLakOt
Xx1kZ6RiIsFBI18cbi1XRrp8Bimbera7tjhbGs0m0T3UEh7j+mClku/tDHicTi9y0yYW9mlCnTeZm91sZQqVBpunP1+cXdqlCtU6nVaDIhk9kZ65Sy6h
4b863d9eXZge6UGmSY6c8zdXp3tr81P5TDLkw2kOiZAH9exZbJ5IprH4EkPl1TM6X66zeYOdPZOV+cY2iS3TolFX3uVnILd0d/nrs6O9nc3VhalcOuZH
cZFSJhZwGK9Ot5erxdHh/t4enCJAwV07ikzi6eHS4g4JRHe0R5K9g/nq4srmYRtLKMNVF3HFXFzmV0gMDuX6/ARXJ16uTuYy3bFQO05gKiV8Nu3m7ABc
3FoFeZ3jUAaqWJ5rbJ9SWEKFHlJj6OoT0wvLa1sHLRQG+/79Nn6nDuWPoQAvbEaABMdaHd4xD0DWpDMSbHfbTFroCBeKfJ8eQv29nd39o7NrKpMnVuqt
no7OnszwKE7RrGzsHJyQMGyYwWxWbcX1cSGAgFe8cHkkZrlYGIHqe9k+SInhnQlmg0aObQkR1rG58NLdaHMHIglI0RSK5dnZ+aXG+tbe4QmEN+Qm6g+f
W7u6PD87wQmUjbXG0vxsGd4c4upMzXKpsXBHu9tuNkCuEcoPQ0lpo9XhDaBwJdU3MJwvTJTK5ZnawvLqBkQ3KPCADA1qD9kZFPlsrjdD9tIETm3g5Amu
BAohK7qH1+1yOu7jZqhS2p2CCo0jUJ93Cm5QX1nb3H7Iz+Bi47gEI5S+XIWqo3OzFWSkoRxWHveAKLKYTvV0JaHsazQSge0ZsDeji8gBDQwS+00gBwSR
TWMF0jNb27hK3w6RoMH5GUjPzNVmZyD5g3MzuIYmLgkHVfZwFbgeolZgOt2LS9j1N9NAuKhbaQrXlpybX1hcwvHTCtFwILW0uDA/V6vO3OV+iMsTmaWH
1FKzBBsucjaAq5vhKn44ywSpGiJTA9kZKBf30HBduAqUWisVcWYJapLB+DQLqhHF6e7q1DUrv+Ue8kxjjwqiTTxN4TykeO5KnjWLnt2XCvteDbD8Q+my
h1Jq42ZInBDPHrbRwD4RePqDUJ22VIag849//NPXRPvTH3GabxoUdXgg04vTE0Eogu52QmLfgqyvyQjl4qGh/yBziV9S4FQKztQYTBa7y4vmR3pwbHrh
m+ckGosvliHbqkVaLhcjq0B6/vVcaSSTDLe7rEatSg52HKdjm+gyDEDlETtpkDXg8fGeHTQ5wLTBHiGcDkJ38QVj3dmRYvWP3z5vwUW2Xn73zVfTyDRD
llslExGl3XEC4oE4ToUEBKNZ7piN7iSArTo4C4Q7BF1CI3a//Qh2N/kDHR3BDlzE1QI5LBEfXRhNceJoNTHdiQTKo4a+CAaD1xwaIg1kgovbnB6oTx4O
hToCPo+rObImgx5GSAIpbRoFY3poRIVmzLK8uyZxTJ+MMWI0KFwtkkjx2Gj1zX1TDjeu5QulfNNQoxzySwGf2w7VvQnbTyG1tDTrWNOJas9txMHrtjuw
J42KYS9UJlfAF8tVkN+DFJYLBgOpEJru0UR6qFCaKo4ND4C97Ax6HWa9WiFBlye3vDg4bm1iwjCi5CXeRnN4DLAGIj+DbtD68sVLEo0tkKkNFqSgSGlC
YEC60gOjkPleWvvuxYvv/lQtjo3khrI9sYAH77oScRltL/b2j88BJ3J2fAi1qbe3oDzy+ub23sHdLaiUttO9jY3nbUypWo8CW38wmuwbzo9ObbLMfasM
hc3X4bcr6QsJNWW5PFXMZ7uiHR4wxSopl9pydHx2fn56vL8DFa/rkOadg6KdeIcOtpLHJyfHB9urq3sU5OEbrZ4gWg6GJ5fprrqhLAhNnbAlKo1KTF/r
0256XgS531ZGM13RgNdptxrVQvrVxdXN9cXJ/tbqUm0Gp41LaJ6XpiGVPb8AbREK5W6sLG+SODy53uaLprIDE9SU5jRJdY2sU3hS9Ei0KjHrxVSQl2O5
C5xyf1fYh1TJZlYLqBdXbz58eHdzsrMyX54klhxkd5C1h2q8o1BndhR5DfXlxWptk4yCi/ZYKjtY1Qtoc85FrtHfmcoQpR4HMt1hp+xlolWqNk0n/Q4b
ala9hAVhh1qrENDPNmqTIwNZXA4Vp/0HMz3xcDAU71tjXW+u1qszKzeG9nh/Yaq0HgyHtQ15oC+PzCnOUUNyfaYyXUg7qO2pDnuhw+2AHKZdpzJ4M1nW
xnkicS46mRvL9sDrhU7YgdbdFQs4LWaHniTMhFtUoWHGDb+Z/wl1DfpvzMmRUmWmDC8RxieQdavOLy0vz09EuYGIXtDlQdf3+txOf7/IZe7V+UWx4Irx
utIf7/C6nRajwWR1OO1GjVIbN7L5Cd9LtVs+YFQ5O7pzs4dGld95oQv2jhaniuPINkJ5zlyhNDO3uDQ32a2ZIa1lN2fqu1cMLl8gzXKkE9OWmHWXO5dj
bgwErRqFmE1F85UFNk3siQ+zX/x/7X1ncyNZst2flD4opA9SvN1nZle7O64NSdiC99577z1AeIJwBOEdSRAADQjQgwS96+5p1S2QzbajmVG8kBTx6sNE
DAZzq1ioypt58uQ5XGgRK6aYlIrICl6ZPBAMW6F3IqM3kV3KpRPwxo0QdHLFWqOW84v2NNlV/D6Wp7b5I8lkfJdxQhxIHSZa2OQ0YBMqBv7udGet2Wj3
dk8v3+IlC2zedz9k+f8CYY3cNKUsLf8isbkzpOg51xzOLheyyQi8Z/uDkWS2WKsV5kUrpICAzZeqTXaXJ5jM5HH8rZYgkF/yE8nqsCVMH3eqy1k4UQwn
8s0NmpSKZnz36u8+wgKGvBDGt1MI/kMzmM8TdE+5t9ltFFLR+VAoksiW271+OyFI7q1Vy/ky4fZ4e33rCk/W+QlHIkckYiGIixSu700VpHVem8Fg9SZK
IQf1u+T33/mZ/0x1JfhuO564SpI6bA+WcLKgW7vDY69210qZRDyRylU7o8nMq553LqYTaSWYCRt/NtjDccR8yahKkuo0nF1yHNKY9lLRRDLiMWqsfl8w
7Pqz7kX0v1u4PymD2YqX6CJJbqUOF3mkMItEDYoUfn/eHnQq+WyuUFvfm4GoNFzPzstt4G4SdBn93fEZRaLazUhF9Uvc26EzeiSp6soOX3alU0mE8ltH
25kOC5XgclF/Mf1zo/a3iotOM1EsifusZTQuZgiWcMgqodzvrTeq1eb68ALPkiiE+JUkhusyoXwmAenhPUet86VFFkjjsIkb8eztqjtqTu3TxfDbTgig
8Zn3IsHr3D/pMN7ydy/Js5NLaVgcrbuv83j8cUmeqhXDBh7hcrff6fQGYxRFqLPoOa/Xw7ZcjLPtljMJZInRpF3eoRzJvH6+G3eL7Zo2Ba5g4+AVHv/K
RhF0t2gs3A8v/K/E4Z94avEK2VW1VIYEbfHyVN01La3WkzYJ9f3Z/s5geHAOlzoGu1mE3UNN+rXwm5CeT2Wq7VadMi5/698dO5zXsYZdeXWG9amdiy9m
/wWdXVPLXiQXF/+qLxPiOLnz8FKXGEW2ZyCm6uF4ua9LVZZjNjkTup8cHRyOLzEUvsqo5WMPds8oN5qdpE3G4undDr2MsZ870VrGb1R0L7tG4gn0GwOc
wUZkltbVMobamET/TfmT60fecBPvyM8WXuHptNUdY7Yp8iYTfrOcQ8LcnJ2cTGbQRKZIJqbPDrc2VxeE+3mfhi80eV0GOW1hvjEmPpxfbLAxc+5MZnl2
lhP8b1SU1nB6eVnP/hCuR6Rz+dBi89xQxbfQVC67N3Qsl5gGr99lUvCoePTNxfnFDApPYXFZhBe9zlojJjipRc0SsdnnMsopYS2b7V9O6kih5j9ILJa0
8VoU9KHj+QTL1G90iXk4m6A7MrliX96h9CCWWLD9sjasUJQ2t8OkFDBIOLgygndwHIlGJ6N/XGk0q1HRVSfjUsot8PpSooed9r8TQe6XUVuA/GJGK/ue
p5P+TSkiLVMm1zf0/KTVYH33srGwLB4yt0k8heRnOp/eIctMDrtJLWZTp+q3GFCVQbM7jWK5GJVhAP6jsflcBjHOSpZUBBF1BvUTlU78T//1P//N+/1P
31kkKijE4EtFdpwOWiP/+aes0SV4xfueIlQrsel91z5FarTB+7iESydDCMAE6jHs60Ed3qMiCuh4ZcFhcPhdOt6tFhLJfI046U/RP/0P63/5019YHRJl
7q/DuzKfJDdos9bd4OmFddnJFPAIoh+oYq1BzDbVbxkyg9ViUEng6hNUj0jDDId+PWzlFxcCCtJ5L+cx2z12NetEDmmlfJUI3Q7pOHiIzvO8EmhlVJqQ
tH1IZjEC9rvy+x5JwSNI7UbVDxSRzu6JVA7xHLnebEL42UhFjhSFGNSrvU4pHffISJcbeY/BZDNKaQcK0RXzcnNBha/ryTfnr2fIxuUff26X2uV4ZnWw
w3wIW8elY46rrxHtmP9B5ClticbeGwpfodPDRadEwGEAgtQ09Zt7dbDZWl5wifAn64tWuUIt5xKG1g5tZV42Nu3KG3IS9t0DjmPNVvPp4nIyPaCb8ji9
01mAvGe6nlSe+AFH5+tS23dEQBvWqJVyCaAXAVIDWB9OxH4e9ppZJ2dmp5U0w/mviIkfF00A/5EfW/YkJc4gadXofUsr/WNI6D2ynMpClX28OLhFNS/9
RFx/RYSzEXPpjMDgSwCBRgHnmXwOiz49AZLo7W+vLrm4c7vrxajLhuA/b/damaBJgGnbiSXZSUJOujq9JYpcDZxpk58Y4dgqT24TxVQ6YwWGSGOxe9JD
PIML2shwCQLwH94j/QRO8FEzk8PB2nJIw8Jf7q3XC+lYwGlUCujQ/VGvFLOKCfsFl5yBf/sLkasL1c+ZhnjrCMuQGP2LjX+8RBEMgEVT3kbTeYLHFB1J
xLlP/BZ4/dODwXot7TeIGQTU2cGgt1IrLMy7jEoRi4K/G2+3lxIBh0mvN7tCqXL3GEMTGbypau+nWTyNI1IEE5lic2uWwgMDDgj+I0bIP6wp+QeLngWN
wI3VSjpk04jYAP+5OT8edhtLCyE3KJEQmguCNhIpdI5IafYvVPpHcxCVI1bqLa7McnVl8wWOIQAXzUUAID6P+4hegeUvTo/2RoP+Sjk97YsjsAn+zcXB
1hpCqEHwH7vVYpniP+lyZ/QKQ2IKAM/FN58oN1b7o1dYMpMNL0lHmvNsFlgdMKMwqNmLyfHh3mhnq9sspmNgoAPBf/gsKhF7fzE+GG494T9wLV2pr27s
ns7hyHBCqTU7/eFEeqm52t0a/TyDiJ8TiR9GHEjgt4WrkIsJnOLvAXymXS0AtAqZkrA88aIA/nN1NgZIxd7+4fHkCoUj0tjC6bXHUzkkRdvc2Tt6+RrR
0X+s/aY977mZy/Pp8jtb/U67Xipk0wAWgOuZwBP+A6iEJIRDAEcTCDAWeWKF1mT3wBl/Klso1Rpt+AQDZJpmKjz5qH41O3NxPkHIOQh9BuAz5SJAH7Kf
4z8SwGWDbypCRpAABpDd7QtF4gsAoAF9zNXuxvYQLm7gsgP0nuEDAX/GU/4MXPts9gE+A2emU/jnI/zH53HCdStSvYOKVm8E9AOP/4kHkgcknelAEMLQ
OTw6Rg5k5gGZRNgZbCHwD0L+QfClR/gnNR0Jmg/BuTlcD7oQtoRnOkYD+vhJhAVUmCJMKx1AAgIEneEIUHTgf8BLT9k5vUf4p16tPOEzwIh+AeBLcQT+
CT8dAAKKwZVG4gkBWioUi6DV22i2V6YIUK/f35gegKEzRX+m5Jwp9Sf/ePWPxKL48zHFgKYg0NThHkGApvb1YByiPmUDARAI6dkjFJ0Ggv4AbKn0yItC
TpCeIj+gTkCOFHJ8ggI9YUCPRvDFZyToo6P4sWH8B4/4j5zhn/zuEcf3j93i849A0O/y2vzD7q2/Yel/t7P8Oy79H8cfN1//ipPaH/hdf8Ul+qv2YF9+
6SurfgDpvnGGP2qYNjf3qfTfo27a5+f4g4ZsU4bWp7ovT2abf9i37mOLJfS3fDDRqN/ov/grHqK/5hn05QkQkybUt84wVfyboqC/YfkvTjCHRpBVkPx+
dXn0o08Feu63LY9YhX4UizAItQ5O2XCYua8uj3/kCKPnnq3Lfu3yERT7GVrG4ac+NwQIh/7CYAhZHnGzwYP8DHnavyED+rz8Jwf2iXgIJ/CYz/2vZlDY
xz8OeHShnlpe4B5/++dFIF/Mk2AdFk/4sD72c23EGTQOerp80KKbgt6A34nFfEWm5dFbB+R0H/xEPlw/4WvrA5OUp+XRj+tj4f8BcC6/qsI/zfzge/3B
rwQ39SojgM9mP9d2RCNNRvjuTA1kkVcWCyF/6xcaOU//Dozf4Gz6SRB2eoenzfnZmU8UaWdeo7DIsDbu0VFuuj68AOFZ0v5zoSEsuGDoIxWpqckKYGGi
ZmdeP7+noIsCnt6pCw94aR6vH4ec8Nvrg//+qTTV1EIM9STa/5FnMKK+/9gjfX6xMEhy/nUV/qlOz2eSiFO3FXDBSLr97BqA3JKp+iniMYv58Ax+JlP0
2ek+VUJ+NBGZ+iU8m4og+s4fext/fX3cb1j/6XKnJmVPKz7Kaz4Hnie12k/Xx+E+/2s+W//RfGJqM/i8mT7Laz9ahDw50T39Zr+i6fSZUvez7/dH5prP
4tWP6z9Fhd+1Phr9pOT9Qcz5k/3mOcWY+zjq/P71vzC/+Mhn6Iv1cb9r/dln/ekPjl3Phm9PfoyoP7o+6lEn+iMV8Y/tCD9kI89R/38rOPap4ug0P/rU
//DJW2aaQn26qeB+x/qYj2Vl5z6yCJ37sF09JVG/ffnPZfI+FaR+yvo+Fk39jZpsv6bE921B1t8s+faHtBexf3j533CS36NY9/uVF3+XIt7v1Ub8fZp7
/666fv+hPfMfx//9Ywr1LWZyUygOmTBrPkrPABhyPuj3edyP+J3XFzBY7O4p/WypBKDBTmdttVUr5RYiPocZmdcC8DKHC0R0JDKlVmO0u/3zsdRSvbuz
tzfc6LSA0knQaVQCmiwNofYQpqovNCZHIFNZPPPpDaK5+Z6v1snpR3HRdTsbdRtlHCqcIQNFl9vbW6BKBOeUEIkhUNjCHdFkgZU6pfCFbGxb0yWbRkmv
UcIgYN/dTg53dwaDndH+wcHBWwLhPZ6pcq3YbQbK4jlNKFcpBKS+KhFzN70WxQlWsdc6FWxXSsVSuVQ4f2clER3SA8qaRuMxPqgDyUxuuVIrzrODXr4M
iykxSIphC+UjVz0Om9WaLB1wu5W39WP8Tux2YV8azuWzGfhv3qgaBv6HodHkO1qfcRuXOd11FgnOzVTJdE+IFZ2+KXPV+SN2dKlZzixkqhu7LffDemV+
x6GL2yO4GUlf69pul0ub7nmnvSA13kOE4q42Ns+bRe01l8v9S+gBkpi1768mTg1X1a1i/K+Hp7fwX+mJOWTKlRJdo3lLy+/1AnIR4bC/OSGLxfpwKS2k
0ZRulma4ijYUFHgcV+/fbWatqgVt05duKOKtQ63NwHk/OX3LhH+DvUpSXZOoFkIREophHtCEWKaQzSJjtwuDOJM96su7KzWKySgk//KAY0gVTIoM4oYN
Zq1AYBAYRmNLTO1y0Iojr04UyNEFv1yIqZceokYvZRLxBBqPR5qsuHEFt0P3jrZLXdPyG+cTBimNVReclVzpUM98r9Xq6lSVTs6jkUk0Jh1/1HCTV+Yd
qktSNUpMyp3L5xLhUAfJfxbbW8qai2yN1W+4aqBjBGYGKdhxw0Xtx2zSS6WnL6+TYjJVOJvvs4qsyJFiO3mniKxc0cB4tJgPejok7Gnbxx4Xg3rmyM85
DNHaDqlQE94V5X9R567FC85095rKlyoRmjSgev0yWU9qadeblYRNQj5vRw0COoUhdVXvhN76OVXWGt6SOCJA6wVcNhoJ93C6XY1apCzSu3GvlPCalCIu
hyc1ztdPSGLLfG549guJwQZ0TzbgeuHeXp+M1ssp+IVRidkU3O3JaKO73h9OsHSJKbBY6QyPL9/A5SeQfyJCuF/uryaHw367srQYD8MvpFYu4rGYDBZX
pDS6w+lSq9cf7I/Prm7vHx4e7m6vLk6ByFB3pVEpLmUXE9GQH/D5kCFB0HypNNfWuhuAOnVwcHh4gIz6Is0EBOxfymXSAOZH8HakWQAHhKdp2OkBhl8f
8fUqMvyKQNalD6zJRtNoslgR+StASIshU7xT5uh8wOdx2cHcI8JORfoTOp1BBHg4gMLmAWOMC4tpQDWNzfuf6IIsBg3Mb4MuEWDu8XlihUZvtrmDyXy1
2QRElfi81w7fTC7jcfpzWixip/xdFk+uswYqKNXSBV0s40N9D32YCdi0EjYZ+O2CWfaT8cnp+SXicICBaHyNs8LZi9CiexCTTZ0pSmpYxYrXKOeScZg3
18fDze460tzYGlxgMDdzJKmlZjZriYljElckEbGwTXHAby7YdLJzvBLEn61CFqD/mf1t/k8/iqhdaE2tdhtulb5YMpXJL6XdVKeNLcHiWmyKctRC+SlV
h9lgMER8BVTM051vo0ZxOP5I5rPZxVSm2FrJK7vuu5HVETnbmPWYiryNTSaERmFYBlMM8zdcY6cA4g8nVmiVFhMLxc5W2X67Vg6NPJZFVxw/K9s2Bkat
YnFDphJwrRCr/xJfGGljYQEKvddYWl47wVxgxSb1u8tzr1Go3Wziw6jxxTWaopDr+BAx6J4VKu9o+f2NkFIMHax3DyEeTx1aTvGpNHWAZzjo4a01FW6W
IHI2QlYu2cCI2WPLslh7rLcb2G+PD68pEoVopxhXlsXKxWiSiuM4RhTOyzkihfbq72lnxoBndGr8drtONekFxPsrFJknIEMiLCuoM2qFYovEtD3QeDgS
MW5pVckmqr1kzukOEzf2ENRaEQ2PwRDoNMywbEFnHVbNG9oepcSB4mut1z8FMLqsMROKjRTQWChR1SgKMLYDwU8IYXazYIHqfqvinFiZRzkoQkebCK3q
KdrXcktJktXMKbzFS5ZCJeXRgS4Abma7YCasBE2iM7lrXVIhzAslrlh2k1NkhnYELe+QbV8ekwVyhVQAKKkQdmZUslGHGY+WPvCw9vyUll0iUMFfTd+I
IyOGR+0r7kNskVQqFnDhcAJhrvaa8wrSaRfMMhBPGmEdj0qiiWzLZyxzehPNzLT2MTQO4MY+kjvP99cLQYOIQbg/7BSiLr0MDnsckdZX2MEw5dbQymCC
IQKBOtAgJmBRVyd7G62lmNeqVwiZJMzl4fb6Sntt42CWyFVag6ni2tbB2Sx6CgBhUDfn44Od/mqtkE5EAm6rQSXhs+lUeGfnApZiOFWot9Y3h/vHgKt+
fjY5OdofbW902nUwNJmahh8rECOA329vKAaEAustwNIDvUF4I9/eRIQAGrVyEYgkLC6AQBEBsnaxR8L6lDlYf5qXbzxO3SPdN9Aae+6BAXo1vNPLlchs
NxD5cwKBwgA4QMrjhGOPUa9VKxFBDslUO0MqY7J5AqDDoDOYgVhCIBQKBcE0ANJxBnM55KmoHTL9Q6bSaSyeSKrQGGy+6GIuuxgP+dw2o0YmYFEBBeUD
8IyUtRgsRKLzZRp75pVk8Qh+lpmohhlaCVnUcOjHAyju7BTMMu8fHJ+8mmK5BKbMlGPszFPCOzgag/giw8vPCJbNSgGdgMW8vYJ/rdVWCxDsexsnc6jz
13iRoWQE8eeIyBYIebTZZY7Drl4wqKT3FP1Z7062lUslk6nUwk6N9N13dGwLB+c/XuO9yheFo/ziYswCGfU0EY6wKWEbTvpQnF236eEdOqgP/sOqKVgL
s/uJN+mxPLqUX0ymcuVqUtywX++7g/lfDnDzzpb08JCJm4OvWyC0/PCnF4srSzzt8kSQqa/XMvFkvrmWM563l4OHYV95PkvG6U7cKTjRKfQYLAJe8gJf
/h5fPDCkkgoC4aRdKLT2Z49QAr3y/uou6lZa9nvUDPHh8mKWIGNxCT+/1Gt+5CjuGaWT3bRZTTnudnYxTKbMn0twKQx9Uu642qMG+irUi1m6OWuU4F8L
sB5rOC9PdW9dITv//fH+OYEv5PTzYXlZol7KLnMpktARjvz3f7zCkf72Z4/SK0ExGgV2u7vBddvEpPuLWYjJwqF5KCYcf3QSpVfj3l0T6ghk0utcnUeY
FdgorFGHjDoL041GKR3eUHAkwuv1nBGVsVu0vzDH9DJzxp5e+Ms/mzGuqiHlj+1JUAO2QLPK1Opl8A4Ev2bon9spA67qsyguyLUwyoIhyRZe/Fw0Cb1Y
rb0kTkpeiFyVe55KI+MhU3RzP6+ldPim3yg6V7jXJVViiC8w+dNDYZ0d2uJUbGtkfW5MESqUUj4L0CXmXvRzRtJmyq2l73jZ+wHqilMqVIdHwvSVwN8l
mcW29A5+Gn8AXR87NxlU/FLCyXoxahWTJs2Ink8j08X25VOGLtp+SYoWt+YobB5fwEd0ZTCzJ8PVnF8npBMejrrFmNsgF7BZcPzx5jZmKQKts9I9nIPI
QNqSBpjus+dHw149F0XiD4uEncaf1f7eDMSSGtyRTLM7HL9+VBNAzV6eHu1ud0H6A+KPDcQfFp1KoTI4IqXBEYhnSvWV3vbo4BihaI8R4ZXeGly/IGIW
EfjlBOMwBjgcONyBcGIxX6rUW6udXn86NbLxOOnylPwk41PV0/lwBAQguIgqfSADTI/HtGfa+0ea/9nMk5QIUBIp/r/ZoP3QBf2sOfnNzuMTsIX+eJ7i
i17izHOzDPNF9xAZjEJ9+PYcguDPzn3RW3sExzHI8AMW/eSoOTVIB32wz1plj7broKsE53uY2UfXR0RmAgtkLL705sYC7uF0ehM7dQBHTXtyoA2BgxBq
35M/AFgHh3wMWjJ47NThEPk+HlkIP/3+B8gfOS/SxIEP3KMX+rSrAi5n2l75uEXw2DtB9ljMUx8DPb0Tj/jw4//wAVp6Nqz+YOuMQhrB0+kK7Oc41PSn
m5t7dqV+/IUf4f9vfP+DB+XTE4FM0X3z+6iPrAs/4M9fIGMfQLsP7fG5D7Av5utf/8gw8VOg9Su427fhx6/idN9CE78O7P3/h/84QtnW4Oh4d72UgOtF
vUalUCjA8FSU1FI1rx+2HHvcfH6PVBPDf2ZNY9yxafX05MawIgu5/M4eJ0sOnChI56NDfFlrdc4nom7dyGFCufuv26m3TPJhEltguE9Wuufqd53IdpSk
5slM+kZOWOETIxvcm2tGWkcvzSzQlFjVoX1rmRRYI4aMIgqBKfczCFldYdU1nsQcojyn595nSrk0GrRr6esHeCwfiyNn5d2Wro3jSwUsyvu+i1DTXUYE
2Hfc2Dv70eo1mc1l0wh3O3m7kHDcSPh8qU2CMjyYPMC/17ub8aBdiHstGqlIrID3w+Zab3MbSTA77UYFyC6n09mlYrWlMgcy9bX1ViHqBAUmGMXk8vgi
qQuzLCkeT9q6dXI4sUMoc+FnOskR1ORKLTW62svx3Wafq8/Nkf07lB/r2dLrktZiD4QDVvXAacF4NmZW3euvfiwY5wpMz0lr5Uj+sBodJShaoVLK8Fsw
fg4xusm5nJATGlpxLsPU4uUrwgXHj5oKPmgUkLBkoYuKzxorXdfamlWEd5JKpgFdxCQRUD3dqmYLj2HNzEAJXjkrKsyxhRwqdNW2YEvqsxAPfc8MnKk7
ywd4Glw/YM+6KRMPv1+JulyxFRTfsTo6m0PNXZ/u9mqZsMuoEPH5Yo0jUqi319a73W5npVkrLWVB5p1IprKFskhlD+fKlULcrZchc+NApYnB4lpmc8L8
7kFZUcO6w/uUOvvli5cBEj3Lh+9PpLWaZFl0oeCeuMIM91D/GvfHXtQMdqc/AOcDGz4PIXyA3TZk/vqvQTGqwgldtZsj8XUzNsmzrEoTB60R/2jkUhb2
RddjaF5JXsaV+VaqNEd2yP5VuAxF7RIyBuJYybglx9quP59VUl+qcRn9LkvCJOBetVQtzTYBy3jxAh9n5+Oc7BxHyKbgTqsGdFFzPg/uj+9IWkvvYKkM
KgE9Xksa4ftTjbqckeYM29QcnMzMzV6Mh51Ket5pUIh4PJHKGspWGm0AeiDKWKCWicdigKG5/Ctb7FPjCXF9fwq8jxweZNNCGuFzM6ipD+lzCEJ2INQs
Goc03fFPOwVo40Pw52AHwWKnqlNg98Ai7Ig5hLaCwXwUrDBIzgR6mAgD4ymEPYbqaXx+/viJovEUh78Sfj+Ew98ef+Ryhc5icwX83lx/uD8erSy5lSqt
VDTv8CzmV9fLS8VjcfYCM3TdRhyL/a18Mba0sjUc7qyvnVmJ0apr+0LqgwwqnC+50kj6fIny6ibrJFg1JY1h8rlKuHUo9ugIe0Os1GZ0U9dRuYpEwWTE
nO+GtkpcAuG47oxP1dInOKxUPF+hvcv5GW6HjEHhas3swZk+QCK4wsVlMv5B1KcJ4QqdTsOtaCh0Um61accWSIplQ+sNjc2iER+248KTJROhHgqVbqSp
m8WNGwKVSsRO1lNm7rutQsQXWGhfMI3Nwentm7d3Z3twwPUYZDwmncmVGX3pxsp6f2Oj311rVZdziwk4rQRK8EtlNhcuCHVml8OR6sCJ61YNfl15AgbV
pLXFFmvN3GLuQJS9xO66Lt0yy0LaHQlkW73NjX6rObGR4nX3zjlH/g8m9XtjtF1PuF2RQrPPPpuvW1JG+89VMi63IYLvz3ATJTLrPfQ+plCXcl6/1AgH
XUslLsahmPYFt2rVlOJx0w6b52XP66A57RIqkaHQMbYujPNUktvqcf38wy57hczjMsgkIqqqJDPIS2t1w4vQa2ZcsXxBYsBx5rwT4h5kDVDF580ecwL7
860TDIGAm91vRvWsu1426HKHS/vwDV0bnV5enh1utXJhu0bEppEpTIHKHlkGzYbVlVa9XACzZkG/3x8Mx1M5Cp0llKv0dqst1R0ejIfNRT2TwSTiVUpz
JFmupOKZI1npHek0eOfkSV0+ndeXW+n319cqtTM3I7s+P75nsv+Mmfs3bayzkvI4Aplqn/+w0PUs283fRWZ+DvUkQRNp1J/hGXR+zh6x0VXT/+dfOOTm
ur25KMfPUU0xp3rTtSyVFI1S1V+WzA6G1yOnQVSxirp170ixGUGtVvXdv/WYq1QhnwHX/K+LciqHUdtoar63/0AKSpYuyAwaET1u+dj7WROh4vUs7jJc
2/76EQaCsDPDWljLvO1mg05XqLCDl+bag+Oz85O9fj0bsqmFLCqZTOfJLaGlUq3Zarca1WI+nQAqCGBWNpJMo75xfJooPXO8Ps6HnlLJL/qYU425Kbvq
o8wTEI9w0+zy0ywKfB8hqHyWLE05QNOU9FP2EJLaPpYJn2WR6C8+x/4fWN4Bgvzo/OEtgSFU6C1WvUrCoeDe352aNEq5Uq13hGvnbHMk4ZW8W0mFw0EX
g0yGy2ocia1ZuJCHUw5igkXkqjXiUm21lU/EM+0jomXAEGJDQ6UmfzDuXJC4LPxk/JYm1CRQais7uUqXtXDQxSlHr+OTiUyZTudcI7HGInXx1NndWq8R
5Woxi8ERi1gUsSfIj+Zx0l2e0ho8pPJ5QPUXf1DLl9LKJm5hW57eZ3jWHshwqUx4u7fslNKuKpq3B3hlYo8VWz35BS4vHsbrabuIeLKyGJpPr57TtLnW
9tHk/PRgs5kNWZV8BplIovMUllC+VGtMn5/cYjwc8HncHiCKt9jprHV6h5c3OBpfpjWaNHI+HTdzfrglEQpFErnaEqicsS3RpFd8V/aajFolDoeUQxBD
lbxURNNOYpT8CkNjkBOFViMXDS/U9ojWIUuMDw8ELHuhkh5BHCZ2vH9D5quTaK2Dm1qByKG//9AdMrVaHhFPFak1znUKdyJVJ+vCeCa3hJeqhHQKg8ej
k8W+sCiRf01ewjAUzh0Sh0OnkInonVKunFW3saEK3dWCLLULAoUMYS83M1YR9bKsvt2aFXjWSP7K7jUGg7oYNRMmPv6wkfB6Y5U9SJoodQb7h/vba+UF
r0HKpkA4PIkh1LoW4GywXCkXl+DoE/K5HTabzeHyhWJA8qGzf3GDpwsUBvj5UQrouFfjUZfH5QvEUjh7rF3zXYu5ecXbklMpEwvmMBABAD801eKDLl0K
0hZIP/yMxqHDhdWVpWgoVh4RnWOBkpI64BPlwXhom8DnQie75wSuOg1ZApLlPg5l+PO/VQdso0FIwpH5CrVnmyV+ozFEU2R7IJaDFFoxg0xls6kURSSl
yJVfokI/40WOIYXHBcqRs1ulQrNk7OH9aUi/jDFV4ftDwqMn3QWzmH5X195tvGbbGpCnNLxCo2dPB7WogQffn7jHHV4eYEXRwsrW7v5oc2UZzvgkLIBJ
EWh8lQMo0haLxQK8d0WCHqfNarHYHJ5A+Ks+xF+zEP9WXfU1GgUSfz760lNl/fT5l/EHCWRfZWF8USY+k14xGMxnl/FMwfw00fnj8QdMhCyV6qub+2f3
cOKGfXN5tNNtV4ujrc3+xuDwhsg3RMrrvXrCzCf9cnN2rJBJJUKBSO1YHJCULq+Osu7VqHQ6daXeapaymcrmDctWPZqsWm7ijvBSpXL0AEFvz07viGx1
dBsL7TuPHfpYa2s4JnB4TDKRyhGpXKX9w2VekkLSxCud9fdsAUhK2Bw2T+20cxvUpeVrvjmWOyYyQXZPwt8cHx1vxeh5pSp2SNXHejcECoUEPRyt5UI2
GbTqUWnDG5Ai1ty/fod9d3W4XgiZxNTrfilf2X7HMSbL8Pt1sDdYr6aDNpWAQYIgMkus93x4fkDnAEwlPT4/yUQiuZgrNrrD8TW8UaCvx8P1Bhyj2vBu
t9YfnUM8faTS7dVjehb6eNDrcHkCuEYTKGwLA5LK7dNTVqx8FofLWSjUaoXF1HL3kmmvnVysWy/9Cr0rGN24wOHvTw4v8ExVdAdPPHQd6nn6cK66jWNx
6UQ8kOh3VQ5PyvwE7hXDEMrV7hk8OM5Q6UwGV+N28luURHANL3LGR3g6g0aG36Tzg8PxIMHIiLjWFlrib0+wBCIecwFnJgGrDFpxSiSO6qwgUNo6vZm7
Phk0016dgHTeyS9kV86pyvlsfX1re7PbLMQ9RhmHAmEweApXaQtFk4uZTAbpdbrtQBdEbzDZnD64zkgATdTe7uQezvmxd6dDMOSYrFbqzdXe8ALim5Kt
wc5qysSaG3aaNSAJC8cmuTU1oulDERuza2UDt6DoUr1RXEwudS7Y7rWbdzuee59QrLV4OhcQ4e3pwQQLB/RDMv0qONHRRJb5bB/P4TOJOIjGU3hbl7cr
0gz2e6zImqg8sARwnAGyLHxDMCjr0+P2pVdMc3QXYoB+FXZucnByeZjlLglo6qVXAm9rgoPzQNQpnNkG7UpSxyUSmJZecr3LG+Or2cujzVrKoxOQLzq5
xGJjTJIF09W1jc3+Wi0XdemlSFcW3oxl5kA4vrC4CNelEeDSY9JrtVqdwWL3fA7w/Brb7Kucv2/RuD6lmGOf48w3GGXfoIFhsV+PP1jMp4HpUwDqaanP
canfH3/ePtw/vMNCJBqbL5YpFHKJALg74N6TCAQgKAYie21zb3+zGrMp+EwaxYioO5vdydYZVW4yy8nDRacJPorVZqNSLK2M3rHNqWY7pb4vBAKJTH54
9vD2dnJ6CzGVgdpwVNJOIlZfutrZ/4VCpxIJZAZPYV9s1EPMkoyj8mZavXsKi0Wn0RhMtlBj0TPXFecjnMCWKh3haXD2Qybi393dzx0tq86yC6tvBM5U
/wpHJBEBraK1FHeI3jQT8foZ05hoDs/u39xf7PcqC169kHw56HTHkMASL7R6g+HOBph3dellXBqJCMcfnRuuJTK5fC67mIyGfC6b2Yg0ATwB4Bx1PYeF
KGC+GI698O2B3/G5KwSpJVA5Clu8urm31y/P6wVUCIOWylVqtcbgjDUnNLnZoiBvRbRioUicyJUrxXyhMXhgm9Pt1bT6esGotbiCq/tXd5fHRxdYuiJQ
39uv6MYeGYBUejdEKhnCQVSOzJ5uNSOsAh9PV7jS9XMSg04lkag0pkBjNbJ7sr36jwSZLz3EkBHbLMzdzd3ccUk1jnszuxRduH2Chh9LFHwjarmYXXhX
DfnS2wRFsNg/OL86P9pqF2JODZ9w2ms0tueYmuBiud3t91ar+bjfqhYxSXgsnspVWHyIv9dCIhpGZl+B2ItGZ7K5JqeT82sUlkBlIc+PTAQXgXj07AUy
RQNRuUrHQmt0crJTjxr4JMzsDJCLVmv0jnjrkqlxurT0UUTFZbK44Wy5Vsov1bYeuPbCxlbR+GZBI1EYHI39m7c344MJhqYMr03OVy0XHgFf7Uis3ZDp
FAiLJ7NkrkK/lxJUeXN4riFWvSCzmFQSkURligxuu3CoGi39ZZbnSA2xFNBRwqJubt9iL5v685g90oFUIeT+wFFptF7NJ9zSd/WAM9bBSv2F7v7ZxeSg
38hHnFoBcdKrVXozNJV/odjsdDvtcibqtaiAmRkGR2bLTJ7AfDSeAJpY8NNj0mtUSqVKY7A4vvFa/pY39TfGH+zXhhV+hW76Zfz52jTFb4o/nwPjfwB/
/l8Ob/56
"""


if __name__ == "__main__":
    main()
