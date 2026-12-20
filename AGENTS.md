# PythonTorusDriftTerminal Repository Instructions

## Scope

PythonTorusDriftTerminal is a single Python 3 script, `torusdrift.py`, that ray-traces glass tori drifting over rows of text in front of a photographed studio, in the terminal with 24-bit colour upper half blocks. It uses the standard library only and has no build step. `checks/js-twin.mjs` is a Node script that compares it with its three.js twin. Do not add third-party packages (numpy included), a `requirements.txt`, a framework, a curses dependency, a backend or analytics unless the project owner explicitly asks.

## Behavior contracts

- Standard library only. `termios` and `tty` are optional: without them (non-POSIX) the scene plays without keyboard or mouse controls.
- The scene logic (the `PAGE` section) is a line-for-line port of the page's own functions in `ThreeJSTorusDrift/index.html`: `viewSize`, `resize`, `layout`, `roam`, `addRing`, `setCount`, `setMotion`, `layoutBackdrop`, `paintRow`/`paintRows` and the animation-loop body. Same constants, same function order and names in snake_case, same order of random draws, same floating-point operation order. Keep the two in step, and never change the page to make the port pass.
- Do not use `sum()` on floats inside the port: since Python 3.12 it uses compensated summation and stops matching the page's plain `+=` loops.
- The page uses `Math.random`; the twin check swaps in mulberry32 on both sides. The live view takes a new seed each run; `--at`, `--dump` and `--bench` default to `SEED = 20261220`.
- The `RENDER` section is an approximation: per-pixel ray tracing (a ray-torus quartic by Ferrari plus two Newton steps) and three.js r170's MeshPhysicalMaterial maths ported from its shader chunks. The `FONT` section is a hand-made bitmap face standing in for Bricolage Grotesque; the twin feeds its widths to the page's `paintRow`, so it checks the layout formula, not the font. The `STUDIO` section is the page's photo and HDR, baked into `STUDIO_DATA` by the hidden `--bake`.
- Each terminal cell is an upper half block `▀`: foreground = top pixel, background = bottom pixel.
- Keys follow the page's panel: `M` motion, `1`-`8` and `+`/`-` tori, `T`/`t` thickness, `R`/`r` roughness, `I`/`i` IOR, `D`/`d` dispersion, each clamped and stepped like the page's slider. The pointer sets the tilt. `Space` (pause) and `Q`/`Esc` (quit) are the terminal's own.
- Unknown keys (arrows, Home, End, F-keys, Shift+arrows) are ignored, never read as Esc. A sequence cut off mid-way is held for up to 0.25 s (`ESC_WAIT`) for its tail, then dropped.
- Everything that depends only on the terminal size is built once in `View`. The live loop is capped at 30 fps; below 12 fps the glass is traced at half width, above 22 it goes back. 8 fixed tori is the slowest scene (about 21 fps full width at 120 × 40).
- Two status lines sit at the top: `torus drift · Roaming · tori 1 · thickness 1.20 · roughness 0.00 · IOR 1.25 · dispersion 4.0`, then the time and keys.
- `--at T` runs the scene from 0 to T seconds in 1/30 s steps and prints one plain-text frame (no escape codes, one letter per cell from ` .,:-~=+*vxo%#&W@`) with the two status lines on top, sized to the terminal (`COLUMNS` and `LINES` win), and exits 0. It never touches terminal modes.
- The live view needs at least 40 × 16; below that it shows "Make the terminal at least 40x16." instead of drawing. A resize rebuilds the size tables and keeps the scene running.
- On every exit (`Q`, `Esc`, Ctrl+C or an error) the terminal is restored: input mode, mouse reporting off, cursor shown, alternate screen left.
- Change the look only when the project owner asks, one part at a time.

## Verification

Byte-compile the script, run the self-checks and the twin check, and print snapshots before committing:

```sh
PYTHONPYCACHEPREFIX="$TMPDIR/pycache" python3 -m py_compile torusdrift.py   # no __pycache__ in the repo
python3 -B torusdrift.py --selftest                                         # exit 0, 7 PASS lines
python3 -B torusdrift.py --selftest-control                                 # exit 1: one term of the ray-torus quartic sign-flipped
node checks/js-twin.mjs                                                     # exit 0: the view maths and --dump 600 match the page to 1e-9
node checks/js-twin.mjs --control                                           # exit 1: the page's roaming speed nudged by 1e-6
COLUMNS=120 LINES=40 python3 -B torusdrift.py --at 12                       # exit 0: 2 status lines, then 38 rows of 120 characters
COLUMNS=30 LINES=10 python3 -B torusdrift.py --at 1                         # exit 0: "Make the terminal at least 40x16."
COLUMNS=120 LINES=40 python3 -B torusdrift.py --bench 60                    # frame rate at full and half width
```

`checks/js-twin.mjs` cuts the page's functions out of `../../ThreeJS/ThreeJSTorusDrift/index.html` (relative to this repository) by name and stops with exit 2 if the page or a function is missing. If one of those functions changes, port the change here and run the twin check again.

The live view, colours, keys and mouse only show in a real terminal, so ask the owner to run `python3 torusdrift.py` and confirm. Do not use screenshots or recordings unless the project owner explicitly authorizes that exact action in the current request.

## Repository safety

- Use `SUDARSHANCHAUDHARI <sunny.sudarshan@gmail.com>` for Git operations.
- Stage files explicitly; do not use `git add .`.
- Never commit `.env*`, credentials, private keys, host-local state, or generated caches.
- Visibility is not decided yet. Treat everything committed here as if it will be world-readable.
- Do not add GitHub Actions workflows.
