#!/usr/bin/env node
// Twin check: runs the three.js page's own functions (cut out of ThreeJSTorusDrift/index.html by name, as its
// checks/td-check.mjs does) and torusdrift.py --dump side by side, and compares them number by number.
// Usage: node checks/js-twin.mjs [STEPS] [--control]
// Exit 0 match, 1 differ, 2 cannot run. --control nudges the page's roaming speed by 1e-6 first, so it must exit 1.
import { existsSync, readFileSync } from 'node:fs';
import { execFileSync } from 'node:child_process';
import { dirname, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
process.on('uncaughtException', (e) => { console.error(e); process.exit(2); });   // a crash is 'cannot run' (2), not 'differs' (1)

const TOL = 1e-9;
const CONTROL = process.argv.includes('--control');
const STEPS = Number(process.argv.slice(2).find((a) => !a.startsWith('--')) || 600);
const repo = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const twin = resolve(repo, '../../ThreeJS/ThreeJSTorusDrift');
const page = resolve(twin, 'index.html');
const vendor = resolve(twin, 'checks/vendor/three.module.js');

function fail2(msg) {
  console.error(msg);
  process.exit(2);
}
if (!existsSync(page)) fail2(`Twin page not found: ${page}\nCheck out ThreeJSTorusDrift at ../../ThreeJS/ThreeJSTorusDrift, relative to this repository.`);
if (!existsSync(vendor)) fail2(`three.js r170 not found: ${vendor}\nFetch it as ThreeJSTorusDrift/AGENTS.md says (checks/vendor/ is gitignored there).`);
const THREE = await import(vendor);
const three = readFileSync(vendor, 'utf8');
const html = readFileSync(page, 'utf8');

// Cut a whole function out of the page by name, matching braces (td-check.mjs's grab()).
function grab(name) {
  const i = html.indexOf(`function ${name}(`);
  if (i < 0) fail2(`function ${name}() is not in the page`);
  let depth = 0, j = html.indexOf('{', i);
  for (; j < html.length; j++) { if (html[j] === '{') depth++; else if (html[j] === '}' && --depth === 0) break; }
  return html.slice(i, j + 1);
}
// Cut one whole line that starts with `start` (after indentation); it must be there exactly once.
function line(start) {
  const lines = html.split('\n').filter((l) => l.trimStart().startsWith(start));
  if (lines.length !== 1) fail2(`expected one line starting "${start}" in the page, found ${lines.length}`);
  return lines[0].trim();
}
// The animation loop's body: renderer.setAnimationLoop(() => { ... });
function loopBody() {
  const head = 'renderer.setAnimationLoop(() => {';
  const i = html.indexOf(head);
  if (i < 0) fail2('renderer.setAnimationLoop(() => { is not in the page');
  let depth = 0, j = i + head.length - 1;
  for (; j < html.length; j++) { if (html[j] === '{') depth++; else if (html[j] === '}' && --depth === 0) break; }
  return html.slice(i + head.length, j);
}

function mulberry32(a) {
  return function () {
    a |= 0; a = a + 0x6D2B79F5 | 0;
    let t = Math.imul(a ^ a >>> 15, 1 | a);
    t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t;
    return ((t ^ t >>> 14) >>> 0) / 4294967296;
  };
}

// The page's module, built from its own lines and functions. Everything outside the page is a stub: no DOM, no WebGL.
// Math.random is the seeded mulberry32 torusdrift.py uses, so both draw the same numbers in the same order.
function buildPage(measure, seed) {
  const body = `
    ${line('const CAM_Z = ')}
    ${line('const cam = new THREE.PerspectiveCamera(')}
    ${line('const VIEW_YAW = ')}
    ${line('const LAMP = ')}
    ${line('const key = new THREE.DirectionalLight(')}
    ${line('key.position.copy(LAMP)')}
    ${line('const ROW_PX = ')}
    ${line('const rowFont = ')}
    ${line('const rowGeo = ')}
    ${line('const textRows = []')}
    ${line('let rowH = 1, rowsW = 1;')}
    ${line('const OUTER = ')}
    ${line('const rings = []')}
    ${line('const bounds = ')}
    ${line('let speed = ')}
    ${line('let front = ')}
    ${line('const sizes = ')}
    ${line('const fixedSpots = ')}
    ${line('const tilt = ')}
    ${line('const tiltTarget = ')}
    ${line('const ORIGIN = ')}
    ${line("let motion = 'roam';")}
    ${grab('paintRow')}
    ${grab('paintRows')}
    ${grab('layoutBackdrop')}
    ${grab('viewSize')}
    ${grab('resize')}
    ${grab('layout')}
    ${grab('roam')}
    ${grab('addRing')}
    ${grab('setCount')}
    ${grab('setMotion')}
    const frame = () => {${loopBody()}};
    // the page's start-up order: resize() (l.374), setMotion(motion) (l.440), setCount(count) (l.454)
    resize();
    setMotion(motion);
    setCount(1);
    return {
      frame, resize, setCount, setMotion, paintRows, layout, viewSize, window, textInput, reduceMotion, clockState,
      get speed() { return speed; }, set speed(v) { speed = v; },
      rings, bounds, sizes, fixedSpots, tilt, tiltTarget, textRows, VIEW_YAW, LAMP, key,
      get rowH() { return rowH; }, get rowsW() { return rowsW; }, get front() { return front; },
    };`;
  const M = Object.create(Math);
  M.random = mulberry32(seed);
  const canvas = () => {
    const c = { width: 300, height: 150 };
    c.getContext = () => ({
      font: '', textBaseline: '', fillStyle: '', strokeStyle: '', lineWidth: 1, lineJoin: '',
      measureText: (s) => {
        if (!(s in measure)) fail2(`no measured width for ${JSON.stringify(s)} in torusdrift.py --dump`);
        return { width: measure[s] };
      },
      fillText() {}, strokeText() {},
    });
    return c;
  };
  const env = {
    THREE, Math: M,
    document: { createElement: () => canvas() },
    window: { innerWidth: DUMP_W, innerHeight: DUMP_H },
    renderer: { setSize() {}, render() {} },
    scene: { add() {}, remove() {} },
    textInput: { value: 'hello world!' },
    ANISO: 1,
    torusGeo: new THREE.BufferGeometry(),
    glassMat: new THREE.MeshBasicMaterial(),
    motionButtons: [],
    localStorage: { getItem: () => null, setItem() {} },
    reduceMotion: { matches: false },
    clockState: { dt: 0 },
  };
  env.clock = { getDelta: () => env.clockState.dt };
  const names = Object.keys(env);
  return new Function(...names, body)(...names.map((n) => env[n]));
}

const DUMP_W = 120, DUMP_H = 76;     // torusdrift.py DUMP_W, DUMP_H
const SEED = 20261220;               // torusdrift.py SEED
const EVENTS = {
  60: ['count', 5], 150: ['motion', 'fixed'], 200: ['tilt', [0.3, -0.2]], 260: ['count', 8], 330: ['motion', 'roam'],
  400: ['resize', [200, 60]], 470: ['count', 2], 520: ['text', 'torus'], 560: ['still', true], 580: ['still', false],
  590: ['tilt', [-0.45, 0.5]],
};

function header(measure) {
  // Photo mapping: three.js r170 negates the rotation for background and environment (left-handed frame).
  // The page's background (equirect JPG) becomes a cube render target and its environment a PMREM, so neither takes
  // the extra cube-texture flip. Check those lines are still in r170, then map directions the way td-check.mjs does.
  for (const s of ['_e1$1.copy( scene.backgroundRotation );', '_e1.copy( envMapRotation );']) {
    const i = three.indexOf(s);
    if (i < 0 || !/^\s*\/\/ accommodate left-handed frame\s*_e1(\$1)?\.x \*= - 1; _e1(\$1)?\.y \*= - 1; _e1(\$1)?\.z \*= - 1;/.test(three.slice(i + s.length))) {
      fail2(`three.js no longer negates the rotation after "${s}"; re-derive the photo mapping`);
    }
  }
  const pg = buildPage(measure, SEED);
  const e = new THREE.Euler(0, pg.VIEW_YAW, 0);
  e.x *= -1; e.y *= -1; e.z *= -1;
  const toPhoto = new THREE.Matrix4().makeRotationFromEuler(e);
  const dirs = [[0, 0, -1], [1, 0, 0], [0.3, 0.2, -0.93], [-0.6, -0.1, -0.79], [0.1, 0.95, 0.2], [0, 0, 1]];
  const uv = dirs.map((d) => {
    const v = new THREE.Vector3(...d).normalize().applyMatrix4(toPhoto);
    // equirectUv() in r170's common.glsl: atan(dir.z, dir.x) * RECIPROCAL_PI2 + 0.5, asin(clamp(dir.y)) * RECIPROCAL_PI + 0.5
    return [Math.atan2(v.z, v.x) * (1 / (2 * Math.PI)) + 0.5, Math.asin(Math.min(1, Math.max(-1, v.y))) * (1 / Math.PI) + 0.5];
  });
  const key = pg.key.position.clone().normalize();
  const euler = [[0.3, -1.1, 0.4], [2.5, 0.7, -0.2], [-4.0, 3.0, 1.0]].map((r) => {
    const m = new THREE.Matrix4().makeRotationFromEuler(new THREE.Euler(...r)).elements;   // column-major
    return [[m[0], m[4], m[8]], [m[1], m[5], m[9]], [m[2], m[6], m[10]]];
  });
  return { view_yaw: pg.VIEW_YAW, photo_uv: uv, key: [key.x, key.y, key.z], euler };
}

function dump(measure, steps) {
  const pg = buildPage(measure, SEED);
  if (CONTROL) pg.speed += 1e-6;
  const out = [];
  for (let n = 1; n <= steps; n++) {
    const ev = EVENTS[n];
    if (ev) {
      const [kind, v] = ev;
      if (kind === 'count') pg.setCount(v);
      else if (kind === 'motion') pg.setMotion(v);
      else if (kind === 'tilt') pg.tiltTarget.set(v[0], v[1]);
      else if (kind === 'resize') {
        pg.window.innerWidth = v[0]; pg.window.innerHeight = v[1]; pg.resize();
        if (CONTROL) pg.speed += 1e-6;
      } else if (kind === 'text') { pg.textInput.value = v; pg.paintRows(); }
      else if (kind === 'still') pg.reduceMotion.matches = v;
    }
    pg.clockState.dt = n % 97 === 0 ? 0.07 : 1 / 30;
    pg.frame();
    out.push({
      n,
      rings: pg.rings.map((r) => [r.mesh.position.x, r.mesh.position.y, r.mesh.position.z, r.heading.x, r.heading.y, r.wander,
        r.mesh.rotation.x, r.mesh.rotation.y, r.mesh.rotation.z, r.mesh.scale.x, r.pace, r.spin, r.yaw]),
      tilt: [pg.tilt.x, pg.tilt.y], bounds: [pg.bounds.x, pg.bounds.y], sizes: [pg.sizes.fixed, pg.sizes.roam],
      speed: pg.speed, front: [pg.front.w, pg.front.h], spots: pg.fixedSpots.map((p) => [p.x, p.y, p.z]),
      rowH: pg.rowH, rowsW: pg.rowsW,
      rows: pg.textRows.map((r) => {
        const m = r.mesh.material.map;
        return [m.offset.x, r.rate, m.repeat.x, r.mesh.position.y, r.solid, r.dir, r.tone, m.image.width];
      }),
    });
  }
  return out;
}

function python(args) {
  let text;
  try {
    text = execFileSync('python3', ['-B', resolve(repo, 'torusdrift.py'), ...args], { encoding: 'utf8', maxBuffer: 1 << 28 });
  } catch (err) {
    fail2(`torusdrift.py ${args.join(' ')} failed: ${err.message}`);
  }
  return text.trim().split('\n').map((l) => JSON.parse(l));
}

function compare(name, js, py) {
  const s = { values: 0, bad: 0, maxAbs: 0, maxRel: 0, worst: '', first: '' };
  const walk = (x, y, path) => {
    if (typeof x === 'number' && typeof y === 'number') {
      s.values++;
      const d = Math.abs(x - y);
      const rel = d === 0 ? 0 : d / Math.max(Math.abs(x), Math.abs(y));
      if (d > s.maxAbs) { s.maxAbs = d; s.worst = path; }
      s.maxRel = Math.max(s.maxRel, rel);
      // NaN on one side only must count: NaN > TOL is false, so test for 'not within' instead.
      const within = (Number.isNaN(x) && Number.isNaN(y)) || d <= TOL || rel <= TOL;
      if (!within && !s.bad++) s.first = `${path}: js ${x} python ${y}`;
    } else if (Array.isArray(x) && Array.isArray(y) && x.length === y.length) {
      x.forEach((v, i) => walk(v, y[i], `${path}[${i}]`));
    } else if (x && y && typeof x === 'object' && typeof y === 'object' && !Array.isArray(x) && !Array.isArray(y)) {
      const keys = new Set([...Object.keys(x), ...Object.keys(y)]);
      for (const k of keys) walk(x[k], y[k], `${path}.${k}`);
    } else {
      s.values++;
      if (x !== y && !s.bad++) s.first = `${path}: js ${JSON.stringify(x)} python ${JSON.stringify(y)}`;
    }
  };
  if (js.length !== py.length) {
    s.bad++;
    s.first = `line count: js ${js.length} python ${py.length}`;
  } else {
    js.forEach((row, i) => walk(row, py[i], `line ${i + 1}`));
  }
  console.log(`${s.bad ? 'FAIL' : 'PASS'}  ${name}: ${js.length} lines, ${s.values} values, ${s.bad} beyond ${TOL}, ` +
    `max abs diff ${s.maxAbs.toExponential(3)}${s.worst ? ` (${s.worst})` : ''}, max rel diff ${s.maxRel.toExponential(3)}`);
  if (s.bad) console.log(`      first difference: ${s.first}`);
  return s.bad === 0;
}

console.log(`page: ${page}`);
if (CONTROL) console.log("control run: the page's roaming speed is nudged by 1e-6, the comparison must fail");
const py = python(['--dump', String(STEPS)]);
const measure = py[0].measure;
const ok1 = compare('view: VIEW_YAW photo mapping, key light, Euler XYZ', [header(measure)], [py[1]]);
const ok2 = compare(`--dump ${STEPS}: layout, roam, addRing, setCount, layoutBackdrop, paintRow, loop`, dump(measure, STEPS), py.slice(2));
process.exit(ok1 && ok2 ? 0 : 1);
