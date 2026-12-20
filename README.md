# PythonTorusDriftTerminal

**Web version:** https://torusdrift-three.sudarshantechlabs.com

**Project page:** https://torusdrift-py.sudarshantechlabs.com

![License: MIT](https://img.shields.io/badge/license-MIT-green) ![Python 3](https://img.shields.io/badge/python-3-blue) ![Terminal](https://img.shields.io/badge/platform-terminal-lightgrey)

> Glass tori drift over rows of your own text in front of the Poly Haven "Studio Small 09" photo, drawn with 24-bit colour half blocks in your terminal.

PythonTorusDriftTerminal is the terminal twin of ThreeJSTorusDrift (three.js r170). It is a single Python file with no dependencies, for anyone who wants a glass torus scene in a terminal window.

## Overview

`torusdrift.py` runs the same scene logic as the three.js page, ported line for line from its twin, [ThreeJSTorusDrift](https://github.com/SUDARSHANCHAUDHARI/ThreeJSTorusDrift): the viewSize, resize, layout, roam, addRing, setCount, setMotion, layoutBackdrop, paintRow/paintRows and the animation-loop body (minus `renderer.render`). The Math.random call order is the same. Each terminal cell is an upper half block `▀` with its own top and bottom colour, so every cell holds two square pixels and the frame reads as a small picture rather than letters. Each pixel is ray-traced: a ray–torus quartic (Ferrari, then two Newton steps) for every torus, and the nearest hit wins. Each glass pixel is then shaded with three.js r170's MeshPhysicalMaterial maths, ported from the shader chunks. Background pixels are the photo plus text, not tone mapped (as on the page). Glass pixels go through ACES filmic.

## Features

- One glass torus roams the screen by default, bouncing off its edges, or up to 8 tori with the page's Roaming and Fixed layouts.
- Your own text scrolls in rows behind the glass, bent and flipped as a ring crosses it.
- Thickness, roughness, IOR and dispersion are live keys, clamped and stepped like the page's sliders.
- The pointer tilts the tori, as the page's `pointermove` does.
- Camera, lights and glass are the page's numbers: a 40° field of view, a key light at intensity 2 plus two glint lights, glass at IOR 1.25, thickness 1.2 and dispersion 4.
- The live view is capped at 30 fps. Below 12 fps it draws at half width and goes back above 22.
- Follows the terminal size and handles resize, down to a 40 × 16 minimum.
- A snapshot mode (`--at`) prints one plain-text frame and exits, with the size settable through `COLUMNS` and `LINES`.

## Usage

```sh
git clone https://github.com/SUDARSHANCHAUDHARI/PythonTorusDriftTerminal.git
cd PythonTorusDriftTerminal
python3 torusdrift.py
```

The picture fills the terminal and follows it when you resize the window. Quit with `Q`, `Esc` or `Ctrl-C`; the terminal is restored on the way out. Tip: shrink the terminal font (`Cmd -`) for more detail.

## Keys

- Mouse click or pointer motion: sets the tilt target
- `M`: Motion, toggles Roaming / Fixed
- `1`-`8`: tori count
- `+` / `-`: step tori count by one
- `T` / `t`: thickness up / down by 0.05
- `R` / `r`: roughness up / down by 0.05
- `I` / `i`: IOR up / down by 0.01
- `D` / `d`: dispersion up / down by 0.1
- `Space`: pause
- `Q` or `Esc`: quit

## Options

- `--count N`: 1-8, default 1
- `--motion roam|fixed`: default roam
- `--text STR`: default `hello world!`, truncated to 40 characters
- `--thickness X`: 0-3, default 1.2
- `--roughness X`: 0-1, default 0
- `--ior X`: 1-2.333, default 1.25
- `--dispersion X`: 0-10, default 4
- `--reduced-motion`: the page's `prefers-reduced-motion` branch
- `--seed N`: seed for the extra tori's random paths. The live view uses a new seed every run, like the page's `Math.random`. `--at`, `--dump` and `--bench` default to `SEED = 20261220`.
- `--at T`: runs the scene from 0 to T in 1/30 s steps and prints one plain-text frame: 2 status lines, then one character per cell from ` .,:-~=+*vxo%#&W@`. No escape codes. It is sized to the terminal, and `COLUMNS`/`LINES` win.
- `--selftest` / `--selftest-control`: exit 0 / must exit 1.
- `--dump STEPS`: JSON lines for the twin check.
- Hidden: `--bench FRAMES` (fps at full and half width with a per-stage breakdown) and `--bake HDR_B64 PHOTO_BMP` (rebuilds `STUDIO_DATA`).

The frame size follows the terminal. Set `COLUMNS` and `LINES` to pick a size, for example `COLUMNS=120 LINES=40 python3 torusdrift.py --at 12`. The smallest size is 40 × 16.

## Requirements

- Python 3, standard library only. Nothing to install.
- A terminal with truecolor (24-bit) support, such as iTerm2, Kitty, WezTerm, Ghostty or Windows Terminal.
- The keys and mouse need a POSIX terminal (macOS or Linux). Elsewhere the scene runs without them.

## How It Works

- **Scene logic.** The `PAGE` section is the page's own `viewSize`, `resize`, `layout`, `roam`, `addRing`, `setCount`, `setMotion`, `layoutBackdrop`, `paintRow` and the animation-loop body, in Python. The page uses `Math.random`; the twin check swaps in mulberry32 on both sides, so both draw the same numbers in the same order, and compares the results to 1e-9.
- **Ray tracing.** Every pixel casts a ray. A torus hit is the smallest root of a quartic (Ferrari's method, then two Newton steps), and the nearest torus wins. Glass pixels are shaded with three.js r170's MeshPhysicalMaterial maths, ported from its shader chunks: Fresnel reflection of the studio, refraction through the ring's thickness at the page's IOR, a per-channel IOR offset for dispersion, and a clear coat. Glass goes through ACES filmic; the background photo and text are not tone mapped, as on the page.
- **Studio.** Python cannot decode the page's JPEG, so the visible band of the photo and the page's HDR lighting are baked into the file (`STUDIO_DATA`, about 186 KB).
- **Text.** The page's Bricolage Grotesque font is not available, so the text is a hand-made 5-wide bitmap face. The twin check feeds its widths to the page's own `paintRow`, so it checks the layout formula, not the font.
- **How the glass reads.** It reads as polished, slightly hazy glass. The page's sharp, magnified upside-down letters inside a ring become light and dark bands at terminal size (a roaming ring is about 35 pixels across), and at 8 tori the rings are just glossy. The haze is real: the page's own screenshot shows it too, from the bright studio reflecting off the glass. Dispersion is barely visible at the default 4; at 10 it gives faint blue and orange rims.
- **Speed.** At 120 × 40 on an M4 Pro, uncapped, full width: 65 fps for one roaming torus, 42 fps for 8 roaming, 21 fps for 8 fixed (33 fps at half width). The system Python 3.9 is about 2.2× slower.

## Checks

```sh
python3 -B torusdrift.py --selftest            # exit 0: ray-torus, Fresnel, Snell, layout, mulberry32, photo centring
python3 -B torusdrift.py --selftest-control    # exit 1: one term of the ray-torus quartic has its sign flipped
node checks/js-twin.mjs                        # exit 0: the page's view maths and 600 steps of its logic match to 1e-9
node checks/js-twin.mjs --control              # exit 1: the page's roaming speed nudged by 1e-6
```

`checks/js-twin.mjs` needs the twin checked out at `../../ThreeJS/ThreeJSTorusDrift` and Node 18 or newer.

## Tech Stack

- **Language**: Python 3, standard library only — no `pip install`, no `requirements.txt`
- **Rendering**: 24-bit ANSI escape codes, one upper half block `▀` per cell with separate top and bottom colours
- **Input**: `termios` and `tty` for cbreak-mode keys and SGR mouse reports, both optional — without them (Windows) the scene runs without keys
- **Maths**: ray–torus quartics (Ferrari plus Newton), Fresnel and Snell refraction, three.js r170's physical material, Gaussian-blurred environment maps, mulberry32 and ACES tone mapping, ported or matched to the three.js twin
- **Build**: none

## License

MIT © 2026 Sudarshan Kishor Chaudhari (SudarshanTechLabs) — see [LICENSE](LICENSE).

---

## About

I'm Sudarshan Kishor Chaudhari, a Senior Quality Engineer, Test Automation specialist, and AI systems builder based in Bangkok, Thailand.

I have 13+ years of experience in software quality engineering, working across SaaS, fintech, gaming, web, mobile, cloud, and digital signage platforms. My background combines hands-on test automation with QA leadership, test strategy, CI/CD, release quality, production investigation, and cross-platform validation.

Alongside my professional QA career, I run [SudarshanTechLabs](https://sudarshantechlabs.com/), my independent engineering and product lab where I design, build, test, and ship software across Android, web, AI, cybersecurity, developer tooling, and cross-platform applications.

### What I work on

- ⚙️ **Quality Engineering & Test Automation** — Playwright, Selenium, Cypress, Appium, API testing, automation frameworks, end-to-end testing, CI/CD, release gates, GitHub Actions, risk-based testing, and production validation
- 🤖 **AI Systems & Automation** — AI agents, multi-agent orchestration, MCP servers, AI-assisted QA, prompt tooling, developer workflows, automation systems, and Claude Code plugins
- 📱 **Mobile & Cross-Platform Applications** — Android applications built with Kotlin and Jetpack Compose, Google Play releases, automated build and publishing pipelines, and cross-platform development spanning iOS, web, Windows, and macOS
- 🌐 **Web Applications & Platforms** — Full-stack applications using Next.js, TypeScript, Firebase, Cloudflare, REST APIs, and modern web infrastructure
- 🛠️ **Developer Tooling & CLI Engineering** — Rust, Python, TypeScript, CLI utilities, multi-repository tooling, build automation, release tooling, and engineering productivity systems
- 🛡️ **Cybersecurity & Observability** — Threat detection, log analysis, security auditing, vulnerability assessment, monitoring, and subscription-focused developer tools
- 📺 **Digital Signage & Device Platforms** — Content validation, playback testing, device compatibility, production investigation, monitoring, and QA across diverse hardware and operating-system environments

My work sits at the intersection of quality engineering, automation, AI, and software development. I approach products with a QA mindset from the beginning: understanding failure modes, designing for testability, automating repetitive work, and building release confidence into the engineering process.

Through SudarshanTechLabs, I also build products and tools from idea to production, covering architecture, development, testing, CI/CD, automation, monitoring, and ongoing maintenance.

🌐 [sudarshantechlabs.com](https://sudarshantechlabs.com/) · 💼 [LinkedIn](https://linkedin.com/in/sudarshan-chaudhari) · 🐙 [GitHub](https://github.com/SUDARSHANCHAUDHARI) · ✉️ [sunny.sudarshan@gmail.com](mailto:sunny.sudarshan@gmail.com)
