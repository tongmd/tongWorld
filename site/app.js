"use strict";

const $ = (selector) => document.querySelector(selector);
const repo = "https://github.com/tongmd/tongWorld";
const source = `${repo}/blob/main/`;
const TAU = 2 * Math.PI;
const root = document.documentElement;
const canvasTokens = {
  prussian: "--prussian", ochre: "--ochre", terracotta: "--terracotta",
  sage: "--sage", plum: "--plum", clay: "--clay",
  grid: "--grid", axis: "--axis", ink: "--ink", muted: "--muted", paper: "--deep",
  serif: "--serif",
};
const rootStyle = getComputedStyle(root);
const colors = Object.fromEntries(Object.entries(canvasTokens).map(([name, token]) =>
  [name, rootStyle.getPropertyValue(token).trim()]));
const lawColors = [colors.prussian, colors.ochre, colors.terracotta, colors.sage, colors.plum, colors.clay];
const motion = matchMedia("(prefers-reduced-motion: reduce)");

function element(tag, content) {
  const node = document.createElement(tag);
  if (content !== undefined) node.textContent = content;
  return node;
}

const localPath = /\/site\/(?:index\.html)?$/.test(location.pathname);
document.querySelectorAll("[data-local]").forEach((node) => {
  if (node instanceof HTMLImageElement) {
    if (localPath) node.src = node.dataset.local;
  } else if (localPath) {
    node.href = node.dataset.local;
  }
});

const galleryImages = [...document.querySelectorAll(".gallery-card img")];
const galleryToggle = $("#gallery-play");
let galleryPlaying = !motion.matches;
function updateGallery() {
  galleryToggle.textContent = galleryPlaying ? "Pause" : "Play";
  galleryToggle.setAttribute("aria-label", galleryPlaying ? "Pause plates" : "Play plates");
  for (const img of galleryImages) {
    let still = img.nextElementSibling;
    if (still?.tagName !== "CANVAS") {
      still = element("canvas");
      still.width = img.width;
      still.height = img.height;
      still.setAttribute("role", "img");
      still.setAttribute("aria-label", img.alt);
      img.after(still);
    }
    if (!galleryPlaying && img.complete && img.naturalWidth) {
      still.getContext("2d").drawImage(img, 0, 0, still.width, still.height);
    }
    still.hidden = galleryPlaying;
    img.hidden = !galleryPlaying;
    if (!galleryPlaying) img.loading = "eager";
  }
}
galleryImages.forEach((img) => img.addEventListener("load", () => {
  if (!galleryPlaying) updateGallery();
}));
galleryToggle.addEventListener("click", () => {
  galleryPlaying = !galleryPlaying;
  updateGallery();
});
updateGallery();
galleryToggle.hidden = false;

// Power series for I₀(h) and I₁(h); h is nonnegative and below 100 here.
function bessel(h) {
  const z = h * h / 4;
  let term = 1;
  let i0 = 1;
  let i1 = h / 2;
  for (let k = 1; k < 180; k++) {
    term *= z / (k * k);
    i0 += term;
    i1 += term * h / (2 * (k + 1));
    if (term < 1e-15 * i0) break;
  }
  return [i0, i1];
}

function bisect(fn, low, high) {
  for (let k = 0; k < 42; k++) {
    const mid = (low + high) / 2;
    if (fn(mid) > 0) high = mid;
    else low = mid;
  }
  return (low + high) / 2;
}

function tiltedMoment(h) {
  const [i0, i1] = bessel(h);
  return i1 / i0;
}

function rate(m) {
  if (m <= 0) return 0;
  const h = bisect((v) => tiltedMoment(v) - m, 0, 100);
  return h * m - Math.log(bessel(h)[0]);
}

const rateGrid = Array.from({ length: 141 }, (_, i) => {
  const m = .99 * i / 140;
  return [m, rate(m)];
});

function circleMinimum(gamma, b) {
  if (gamma * b <= 1 + 1e-12) return 0;
  return tiltedMoment(bisect((h) => {
    const m = tiltedMoment(h);
    return h - 2 * gamma * b * m / (1 + b * m * m);
  }, 1e-8, 5));
}

function criticalJ(q) {
  return q === 2 ? 2 : 2 * (q - 1) * Math.log(q - 1) / (q - 2);
}

function lawFraction(j, q) {
  if (j <= criticalJ(q)) return 1 / q;
  return bisect((s) => Math.log((q - 1) * s / (1 - s)) - j * (q * s - 1) / (q - 1),
    q === 2 ? .500000001 : (q - 1) / q, 1 - 1e-12);
}

function randomStream(seed) {
  return () => {
    seed = (Math.imul(1664525, seed) + 1013904223) >>> 0;
    return seed / 4294967296;
  };
}

const models = {
  circle: {
    fields: [["gamma", "γ", 1.55, 0, 3, .01],
      ["n", "n", 64, 16, 96, 1], ["sigma", "σ", 0, 0, .7, .01]],
    plots: ["Phases on the unit circle", "Exact mean-field free energy"],
  },
  law: {
    fields: [["gamma", "γ", 10.5, 0, 14, .01],
      ["q", "Q", 4, 2, 6, 1], ["b", "b", .9, .2, 1, .01]],
    plots: ["36 interfaces", "Dense mean-field equilibrium"],
  },
  witten: {
    fields: [["h", "h", 2.4, 0, 4, .01],
      ["sign", "Ψ", 1, [[1, "Toric"], [-1, "Signed"]]]],
    plots: ["Density, potential and ground state", "Plaquette flip on the loop subspace"],
  },
};

const PLOT_WIDTH = 420;
const PLOT_HEIGHT = 285;
const [left, right] = ["#plot-left", "#plot-right"].map((selector) => {
  const canvas = $(selector);
  const scale = Math.min(window.devicePixelRatio || 1, 2);
  canvas.width = PLOT_WIDTH * scale;
  canvas.height = PLOT_HEIGHT * scale;
  const context = canvas.getContext("2d");
  context.scale(canvas.width / PLOT_WIDTH, canvas.height / PLOT_HEIGHT);
  return context;
});
const tabButtons = [...document.querySelectorAll("[role=tab]")];
let selected = "circle";
let params, random, state;
let playing = !motion.matches;
let dirty = true;
let priorTime = 0;
let visible = false;

function fixed(n, decimals = 2) { return n.toFixed(decimals); }

function initializeSample() {
  random = randomStream(918407);
  if (selected === "circle") {
    const theta = Array.from({ length: params.n }, () => TAU * random());
    state = {
      theta, x: theta.reduce((s, t) => s + Math.cos(t), 0),
      y: theta.reduce((s, t) => s + Math.sin(t), 0),
    };
  } else if (selected === "law") {
    const labels = Array.from({ length: 36 }, () => Math.floor(params.q * random()));
    const counts = new Array(params.q).fill(0);
    labels.forEach((label) => { counts[label]++; });
    state = { labels, counts };
  } else {
    state = { time: 0 };
  }
  dirty = true;
}

function loadModel() {
  const model = models[selected];
  params = Object.fromEntries(model.fields.map(([key, , value]) => [key, value]));
  const fields = model.fields.map(([key, title, value, min, max, step]) => {
    const label = element("label");
    label.className = "field";
    const info = element("span", title);
    label.append(info);
    const isSelect = Array.isArray(min);
    const control = element(isSelect ? "select" : "input");
    control.id = `control-${key}`;
    if (isSelect) {
      for (const entry of min) {
        const [optionValue, optionText] = Array.isArray(entry) ? entry : [entry, entry];
        const option = element("option", optionText);
        option.value = optionValue;
        control.append(option);
      }
    } else {
      Object.assign(control, { type: "range", min, max, step });
    }
    control.value = value;
    label.append(control);
    const out = element("output");
    if (!isSelect) {
      out.htmlFor = control.id;
      const format = (x) => fixed(x, step === 1 ? 0 : 2);
      out.textContent = format(value);
      label.append(out);
      control.addEventListener("input", () => { out.textContent = format(+control.value); });
    }
    control.addEventListener("input", () => {
      params[key] = +control.value;
      if (key === "n" || key === "q") initializeSample();
      dirty = true;
    });
    return label;
  });
  $("#controls").replaceChildren(...fields);
  const [leftTitle, rightTitle] = model.plots;
  left.canvas.setAttribute("aria-label", leftTitle);
  right.canvas.setAttribute("aria-label", rightTitle);
  const equation = $("#lab-equation");
  equation.replaceChildren($("#equation-" + selected).content.cloneNode(true));
  initializeSample();
}

function switchTab(tab) {
  for (const button of tabButtons) {
    button.setAttribute("aria-selected", String(button === tab));
    button.tabIndex = button === tab ? 0 : -1;
  }
  const observer = tab.dataset.model === "observer";
  $("#observer").hidden = !observer;
  $("#model").hidden = observer;
  if (observer) {
    updateObservation();
    return;
  }
  selected = tab.dataset.model;
  $("#model").setAttribute("aria-labelledby", tab.id);
  loadModel();
}

tabButtons.forEach((tab, index) => {
  tab.addEventListener("click", () => switchTab(tab));
  tab.addEventListener("keydown", (event) => {
    const keys = { ArrowLeft: -1, ArrowRight: 1, Home: -index, End: tabButtons.length - 1 - index };
    if (!(event.key in keys)) return;
    event.preventDefault();
    const next = tabButtons[(index + keys[event.key] + tabButtons.length) % tabButtons.length];
    switchTab(next);
    next.focus();
  });
});

function updatePlay() {
  $("#play").textContent = playing ? "Pause" : "Play";
}
$("#play").addEventListener("click", () => {
  playing = !playing;
  updatePlay();
});
$("#reset").addEventListener("click", () => {
  loadModel();
  $("#reset").focus();
});

function advanceCircle() {
  const { n, gamma, sigma } = params;
  const b = Math.exp(-sigma * sigma);
  const { theta } = state;
  for (let k = 0; k < n; k++) {
    const i = Math.floor(random() * n);
    const old = theta[i];
    const proposal = TAU * random();
    const nx = state.x + Math.cos(proposal) - Math.cos(old);
    const ny = state.y + Math.sin(proposal) - Math.sin(old);
    const reward = (x, y) => Math.log1p(b * (x*x + y*y) / (n*n));
    const delta = n * gamma * (reward(nx, ny) - reward(state.x, state.y));
    if (delta >= 0 || Math.log(random()) < delta) {
      theta[i] = proposal;
      state.x = nx;
      state.y = ny;
    }
  }
}

function advanceLaw() {
  const { q, b, gamma } = params;
  const { labels, counts } = state;
  const coupling = gamma * Math.log1p(b*b/2) / labels.length;
  for (let k = 0; k < labels.length; k++) {
    const i = Math.floor(random() * labels.length);
    counts[labels[i]]--;
    const weights = counts.map((n) => Math.exp(coupling*n));
    let remaining = random() * weights.reduce((a, c) => a+c, 0);
    let choice = 0;
    while (choice < q - 1 && remaining >= weights[choice]) remaining -= weights[choice++];
    labels[i] = choice;
    counts[choice]++;
  }
}

function paint(ctx) {
  ctx.fillStyle = colors.paper;
  ctx.fillRect(0, 0, PLOT_WIDTH, PLOT_HEIGHT);
}

function path(ctx, points, color, width = 1, dash = []) {
  ctx.beginPath();
  points.forEach(([x, y], i) => i ? ctx.lineTo(x, y) : ctx.moveTo(x, y));
  ctx.strokeStyle = color;
  ctx.lineWidth = width;
  ctx.setLineDash(dash);
  ctx.stroke();
  ctx.setLineDash([]);
}

function arrow(ctx, origin, tip, color) {
  const dx = tip[0] - origin[0];
  const dy = tip[1] - origin[1];
  if (Math.hypot(dx, dy) < 1) return;
  const angle = Math.atan2(dy, dx);
  const head = Math.min(7, Math.hypot(dx, dy));
  const wing = (offset) => [tip[0] - head * Math.cos(angle + offset),
    tip[1] - head * Math.sin(angle + offset)];
  path(ctx, [origin, tip], color, 1.7);
  path(ctx, [wing(-.5), tip, wing(.5)], color, 1.7);
}

function dot(ctx, x, y, r, color, hollow = false) {
  ctx.beginPath();
  ctx.arc(x, y, r, 0, TAU);
  ctx.fillStyle = hollow ? colors.paper : color;
  ctx.fill();
  if (hollow) {
    ctx.strokeStyle = color;
    ctx.lineWidth = 1.4;
    ctx.stroke();
  }
}

function text(ctx, content, x, y, color = colors.muted, align = "left", size = 12) {
  ctx.font = `italic ${size}px ${colors.serif}`;
  ctx.fillStyle = color;
  ctx.textAlign = align;
  ctx.fillText(content, x, y);
}

function ring(ctx, x, y, r) {
  ctx.beginPath();
  ctx.arc(x, y, r, 0, TAU);
  ctx.strokeStyle = colors.grid;
  ctx.lineWidth = 1;
  ctx.stroke();
}

function compass(ctx, x, y, r) {
  ctx.save();
  ctx.globalAlpha = .5;
  for (const factor of [.49, .85, 1.09]) ring(ctx, x, y, r*factor);
  for (let i = 0; i < 8; i++) {
    const angle = i*TAU/8;
    const c = Math.cos(angle), s = Math.sin(angle);
    const tx = x + c*r*1.09, ty = y + s*r*1.09;
    path(ctx, [[x, y], [tx, ty]], colors.grid, .6);
    path(ctx, [[tx-4*s, ty+4*c], [tx+4*s, ty-4*c]], colors.grid, .6);
  }
  ctx.restore();
  ctx.beginPath();
  ctx.arc(x, y, r, 0, TAU);
  ctx.strokeStyle = colors.muted;
  ctx.lineWidth = .75;
  ctx.stroke();
}

function chart(ctx, xRange, yRange, xTicks, yTicks, xlabel, ylabel) {
  const area = { x: 50, y: 27, w: 346, h: 209 };
  const X = (x) => area.x + (x-xRange[0]) / (xRange[1]-xRange[0]) * area.w;
  const Y = (y) => area.y + (yRange[1]-y) / (yRange[1]-yRange[0]) * area.h;
  for (const [x, label] of xTicks) {
    path(ctx, [[X(x), area.y+area.h], [X(x), area.y+area.h+4]], colors.axis, .75);
    text(ctx, label, X(x), area.y + area.h + 17, colors.muted, "center");
  }
  for (const [y, label] of yTicks) {
    path(ctx, [[area.x, Y(y)], [area.x + area.w, Y(y)]], colors.grid, .65, [1, 4]);
    text(ctx, label, area.x-8, Y(y)+4, colors.muted, "right");
  }
  path(ctx, [[area.x, area.y], [area.x, area.y + area.h], [area.x + area.w, area.y + area.h]], colors.axis, .8);
  text(ctx, xlabel, area.x + area.w/2, 273, colors.muted, "center");
  text(ctx, ylabel, area.x, 16);
  return {
    line(values, color, width = 1.6, dash = []) {
      ctx.save();
      ctx.beginPath();
      ctx.rect(area.x-1, area.y-1, area.w+2, area.h+2);
      ctx.clip();
      path(ctx, values.map(([x, y]) => [X(x), Y(y)]), color, width, dash);
      ctx.restore();
    },
    wash(values, color, alpha) {
      ctx.save();
      ctx.globalAlpha = alpha;
      ctx.beginPath();
      ctx.moveTo(X(values[0][0]), Y(0));
      values.forEach(([x, y]) => ctx.lineTo(X(x), Y(y)));
      ctx.lineTo(X(values.at(-1)[0]), Y(0));
      ctx.fillStyle = color;
      ctx.fill();
      ctx.restore();
    },
    point(x, y, color, hollow = false) {
      dot(ctx, X(x), Y(y), 3.6, color, hollow);
    },
  };
}

function readMeasures(readout) {
  $("#measurements").textContent = readout;
}

function drawCircle() {
  const { gamma, n, sigma } = params;
  const { theta, x, y } = state;
  const b = Math.exp(-sigma*sigma);
  const m = Math.hypot(x, y)/n;
  const eq = circleMinimum(gamma, b);
  const [cx, cy, r] = [210, 137, 91];
  const direction = Math.atan2(y, x);
  const tilt = eq ? bisect((h) => tiltedMoment(h) - eq, 0, 6) : 0;
  const normalizer = bessel(tilt)[0];
  const polar = Array.from({ length: 121 }, (_, i) => {
    const angle = i*TAU/120;
    const radius = r + 7*Math.exp(tilt*Math.cos(angle-direction))/normalizer;
    return [cx+radius*Math.cos(angle), cy-radius*Math.sin(angle)];
  });
  left.save();
  left.beginPath();
  polar.forEach(([px, py], i) => i ? left.lineTo(px, py) : left.moveTo(px, py));
  left.closePath();
  left.moveTo(cx+r, cy);
  left.arc(cx, cy, r, 0, TAU);
  left.fillStyle = colors.prussian;
  left.globalAlpha = .14;
  left.fill("evenodd");
  left.restore();
  compass(left, cx, cy, r);
  path(left, polar, colors.prussian, .9);
  for (const angle of theta) {
    const dx = r * Math.cos(angle);
    const dy = -r * Math.sin(angle);
    path(left, [[cx+.92*dx, cy+.92*dy], [cx+dx, cy+dy]], colors.muted, .75);
  }
  const tip = [cx+r*x/n, cy-r*y/n];
  arrow(left, [cx, cy], tip, colors.terracotta);
  text(left, "mₙ", tip[0], tip[1]-9, colors.terracotta, "center", 15);
  text(left, "0", cx+128, cy+5, colors.muted, "center", 14);
  text(left, "π", cx-128, cy+5, colors.muted, "center", 14);
  text(left, "π/2", cx, cy-115, colors.muted, "center", 14);
  text(left, "3π/2", cx, cy+120, colors.muted, "center", 14);

  const potential = (s, i) => i - gamma * Math.log1p(b*s*s);
  const maxM = Math.min(.99, Math.max(.93, m + .015));
  const maxV = Math.max(.5, Math.ceil(potential(maxM, rate(maxM))*2)/2);
  const minV = Math.min(-.25, Math.floor(potential(eq, rate(eq))*4)/4 - .02);
  const p = chart(right, [0, maxM], [minV, maxV],
    [0, .2, .4, .6, .8].map((v) => [v, fixed(v, 1)]),
    [-.5, -.25, 0, .5, 1, 1.5, 2].filter((v) => v >= minV && v <= maxV).map((v) => [v, String(v)]),
    "m", "Vγ,σ(m)");
  for (const reference of [.5, 1, 2]) {
    p.line(rateGrid.map(([s, i]) => [s, i-reference*Math.log1p(b*s*s)]), colors.grid, .8, [2, 3]);
  }
  p.line(rateGrid.map(([s, i]) => [s, potential(s, i)]), colors.prussian);
  p.line([[eq, minV], [eq, potential(eq, rate(eq))]], colors.terracotta, .8, [1, 3]);
  p.point(eq, potential(eq, rate(eq)), colors.terracotta);
  if (m <= maxM) p.point(m, potential(m, rate(m)), colors.prussian, true);
  readMeasures(`mₙ = ${fixed(m, 3)}    mγ = ${fixed(eq, 3)}    γc = ${fixed(1/b, 3)}`);
}

const network = Array.from({ length: 36 }, (_, i) => {
  const angle = TAU*i/36 - Math.PI/2;
  return [210+101*Math.cos(angle), 133+101*Math.sin(angle)];
});

function drawLaw() {
  const { q, b, gamma } = params;
  const beta = Math.log1p(b*b/2);
  const gc = criticalJ(q)/beta;
  const limit = Math.max(14, Math.ceil(gc*1.15));
  const eq = lawFraction(gamma*beta, q);
  const { labels, counts } = state;
  const max = Math.max(...counts);
  compass(left, 210, 133, 101);
  left.save();
  left.globalAlpha = .10;
  left.lineWidth = .7;
  for (let i = 0; i < labels.length; i++) {
    for (let j = i + 1; j < labels.length; j++) {
      if (labels[i] !== labels[j]) continue;
      const [x, y] = network[i];
      left.beginPath();
      left.moveTo(x, y);
      left.quadraticCurveTo(210, 133, ...network[j]);
      left.strokeStyle = lawColors[labels[i]];
      left.stroke();
    }
  }
  left.restore();
  network.forEach(([x, y], i) => dot(left, x, y, 3.4, lawColors[labels[i]]));
  counts.forEach((count, i) => {
    const x = 210 + (i-(q-1)/2)*51;
    dot(left, x-12, 265, 3.5, lawColors[i]);
    text(left, String(count), x-3, 269, colors.ink);
  });

  const ticks = [0, 1, 2, 3, 4].map((k) => [limit*k/4, String(+(limit*k/4).toFixed(2))]);
  const p = chart(right, [0, limit], [0, 1.05], ticks,
    [0, .25, .5, .75, 1].map((v) => [v, String(v)]), "γ", "Mₗₐw");
  const jump = (q-1)/q;
  p.line([[0, 1/q], [gc, 1/q]], colors.prussian);
  const ordered = Array.from({ length: 82 }, (_, i) => {
    if (i === 0) return [gc, jump];
    const g = gc+(limit-gc)*i/81;
    return [g, lawFraction(g*beta, q)];
  });
  p.line(ordered, colors.prussian);
  if (q > 2) p.line([[gc, 1/q], [gc, jump]], colors.terracotta, 1, [4, 4]);
  p.point(gamma, eq, colors.terracotta);
  p.point(gamma, max/labels.length, colors.prussian, true);
  readMeasures(`Mₙ = ${fixed(max/labels.length)}    Mₗₐw = ${fixed(eq)}    γc = ${fixed(gc)}`);
}

function drawWitten() {
  const { h, sign } = params;
  const normalizer = bessel(h)[0];
  const ticks = [[-Math.PI, "−π"], [-Math.PI/2, "−π/2"], [0, "0"], [Math.PI/2, "π/2"], [Math.PI, "π"]];
  const p = chart(left, [-Math.PI, Math.PI], [-2.12, 4.4], ticks,
    [-2, 0, 2, 4].map((v) => [v, String(v)]), "θ", "Veff(θ), ψ₀");
  const theta = Array.from({ length: 151 }, (_, i) => TAU*i/150 - Math.PI);
  const potential = theta.map((t) => [t, h*h/4*Math.sin(t)**2 - h/2*Math.cos(t)]);
  const ground = theta.map((t) => [t, Math.exp(h*Math.cos(t)/2)/Math.sqrt(normalizer)]);
  for (const t of [-Math.PI/2, 0, Math.PI/2]) p.line([[t, -2.12], [t, 4.4]], colors.grid, .65);
  p.line([[-Math.PI, 0], [Math.PI, 0]], colors.muted, .75);
  p.wash(ground, colors.terracotta, .08);
  p.wash(potential.map(([t, v]) => [t, Math.min(0, v)]), colors.prussian, .15);
  p.line(ground, colors.terracotta);
  p.line(potential, colors.prussian);
  text(left, "Veff", 330, 16, colors.prussian);
  text(left, "ψ₀", 369, 16, colors.terracotta);

  const color = sign === 1 ? colors.sage : colors.terracotta;
  text(right, sign === 1 ? "Toric  |Ψ₊⟩" : "Signed  |Ψ₋⟩", 210, 23, colors.muted, "center");
  text(right, "⇄", 210, 80, colors.muted, "center", 23);
  [116, 304].forEach((x, i) => {
    const square = [[x-27, 50], [x+27, 50], [x+27, 100], [x-27, 100], [x-27, 50]];
    path(right, square, colors.muted, 1, i ? [] : [3, 3]);
    text(right, i ? "|1111⟩" : "|0000⟩", x, 125, colors.ink, "center", 15);
    const t = -sign*state.time + (sign < 0 && i ? Math.PI : 0);
    const y = 180;
    const r = 32;
    compass(right, x, y, r);
    const tip = [x+r*Math.cos(t), y-r*Math.sin(t)];
    arrow(right, [x, y], tip, color);
    path(right, [[x-24, 226], [x+24, 226]], colors.grid, .75);
    path(right, [[x-24, 226], [x, 226]], color, 1.15);
    text(right, "0.50", x, 245, colors.ink, "center");
  });
  const eigenvalue = sign === 1 ? "+1" : "−1";
  text(right, `⟨Bₚ⟩ = ${eigenvalue}`, 210, 271, color, "center", 15);
  readMeasures(`Veff(0) = ${fixed(-h/2)}    E₀ = 0    ⟨Bₚ⟩ = ${eigenvalue}`);
}

const draw = { circle: drawCircle, law: drawLaw, witten: drawWitten };

function frame(time) {
  let updated = false;
  if (visible && playing && time - priorTime >= 50) {
    if (selected === "circle") advanceCircle();
    else if (selected === "law") advanceLaw();
    else state.time = (state.time + Math.min((time-priorTime)/1000, .09)*1.6) % TAU;
    priorTime = time;
    updated = true;
  }
  if (dirty || updated) {
    paint(left);
    paint(right);
    draw[selected]();
    dirty = false;
  }
  requestAnimationFrame(frame);
}

if ("IntersectionObserver" in window) {
  new IntersectionObserver(([entry]) => { visible = entry.isIntersecting; })
    .observe($(".plots"));
} else visible = true;
document.fonts.ready.then(() => { dirty = true; });
loadModel();
updatePlay();
requestAnimationFrame(frame);

const alphabet = $("#alphabet");
const capacity = $("#capacity");
const tolerance = $("#tolerance");
const initialRecord = [0, 2, 0, 2, 1, 0, 1, 0, 2, 1, 2, 1];
const cells = initialRecord.map((value, index) => {
  const cell = element("button", value);
  cell.addEventListener("click", () => {
    cell.textContent = (Number(cell.textContent) + 1) % Number(alphabet.value);
    updateObservation();
  });
  cell.dataset.position = "Row " + (Math.floor(index / 4) + 1) + ", column " + (index % 4 + 1);
  $("#cells").append(cell);
  return cell;
});
const readings = [28, 34, 52, 42].map((value, i) => {
  const label = element("label", "Reading " + (i + 1));
  label.className = "field";
  const slider = element("input");
  slider.type = "range";
  slider.defaultValue = value;
  slider.addEventListener("input", updateObservation);
  label.append(slider, element("output"));
  $("#readings").append(label);
  return slider;
});

function categoricalTest() {
  const q = Number(alphabet.value);
  const k = Number(capacity.value);
  const columns = ["", "", "", ""];
  cells.forEach((cell, i) => {
    const value = Number(cell.textContent) % q;
    cell.textContent = value;
    cell.setAttribute("aria-label", cell.dataset.position + ", reading " + value);
    columns[i % 4] += value;
  });
  const used = new Set(columns).size;
  const profiles = q ** 3;
  // S(4,j) partitions of the four contexts into j nonempty classes.
  const partitions = [1, 7, 6, 1];
  let count = 0;
  let assignments = 1;
  for (let j = 0; j < k; j++) {
    assignments *= profiles - j;
    count += partitions[j] * assignments;
  }
  const total = profiles ** 4;
  $("#reference-rate").textContent = count.toLocaleString("en-US") + " of " +
    total.toLocaleString("en-US") + " possible records pass.";
  return { pass: used <= k, p: count / total, detail: used + (used === 1 ? " profile" : " profiles") };
}

function continuousTest() {
  const values = readings.map((slider) => {
    slider.nextElementSibling.value = fixed(slider.value / 100);
    return Number(slider.value);
  });
  const width = Math.max(...values) - Math.min(...values);
  const center = (Math.max(...values) + Math.min(...values)) / 200;
  tolerance.nextElementSibling.value = fixed(tolerance.value / 100);
  const t = tolerance.value / 50;
  const p = 4 * t ** 3 - 3 * t ** 4;
  $("#reference-rate").textContent = "Four independent uniform readings on [0, 1] pass with probability " +
    percentage(p) + ". Their range must be at most " + fixed(t) + ".";
  return { pass: width <= 2 * tolerance.value, p, detail: "Best center " + fixed(center, 3) };
}

function percentage(p) {
  return (100 * p).toLocaleString("en-US", { maximumSignificantDigits: 4 }) + "%";
}

function updateObservation() {
  const { pass, p, detail } = $("#discrete-record").hidden ? continuousTest() : categoricalTest();
  const verdict = $("#test-result");
  verdict.value = detail + (pass ? " — Pass" : " — Fail");
  verdict.dataset.pass = pass;
  $("#fresh").value = percentage((1 + p) / 2);
  $("#shared").value = percentage(pass ? (1 + p * p) / (1 + p) : p);
  let explanation = "A pass favors the rule that admits only passing records. A fresh toss removes that information.";
  if (!pass) explanation = "A failure identifies the unrestricted rule. Only a shared toss carries this information forward.";
  if (p === 1) explanation = "Every record passes. The two rules now give identical predictions.";
  $("#test-explanation").textContent = explanation;
}

function setMeasurement(continuous) {
  $("#categorical").setAttribute("aria-pressed", String(!continuous));
  $("#continuous").setAttribute("aria-pressed", String(continuous));
  $("#discrete-record").hidden = continuous;
  $("#continuous-record").hidden = !continuous;
  updateObservation();
}
$("#categorical").addEventListener("click", () => setMeasurement(false));
$("#continuous").addEventListener("click", () => setMeasurement(true));
for (const field of [alphabet, capacity, tolerance]) field.addEventListener("input", updateObservation);
$("#record-reset").addEventListener("click", () => {
  if ($("#continuous-record").hidden) {
    alphabet.value = "3";
    capacity.value = "2";
    cells.forEach((cell, index) => { cell.textContent = initialRecord[index]; });
  } else {
    for (const slider of [...readings, tolerance]) slider.value = slider.defaultValue;
  }
  updateObservation();
});

function openLinkedStudy() {
  if (location.hash === "#tab-observer") switchTab($("#tab-observer"));
}
window.addEventListener("hashchange", openLinkedStudy);
document.querySelector('a[href="#tab-observer"]').addEventListener("click", () => switchTab($("#tab-observer")));
openLinkedStudy();

const statuses = ["Proved", "Conditional", "Evidence", "Obstruction", "Open"];
const questions = [
  ["Arithmetic tensor geometry", [
    [0, "For cyclic addition modulo 25 with at most ten rank-one terms, changing the correction modulus from 5 to 25 raises the denominator growth exponent from 3/2 to 2.", "TongWorld/PowerLevel.lean#L63", "General theorem in Lean"],
    [0, "When the period and correction modulus are powers of the same prime, allowing an extra polynomial factor does not reduce the degree budgets needed for a cover.", "TongWorld/PowerFactor.lean#L32", "Exact factorization criterion"],
    [2, "Small cases can also be checked by enumerating polynomial pairs and their lifts.", "scripts/check_power.py", "Independent checks"],
  ]],
  ["Observer constraints", [
    [0, "With a shared rule, passing the first test raises the next pass probability by (1 − p)² / (2 + 2p) in the two-rule experiment.", "paper/ObserverConstraints.pdf#page=2", "Two experiments"],
    [1, "Under bounded loss and the stated sampling assumptions, local acceptance selects laws below the distortion threshold.", "paper/derivations/observer-general.tex", "General theorem"],
    [2, "Three possible readings and two profiles admit 4,941 of the 531,441 records.", "experiments/observer_small_arrays_exact.json", "Exact counts"],
  ]],
  ["Critical fluctuations on the circle", [
    [0, "The circle ensemble has a quartic critical window at γ = 1.", "paper/ConfigurationStatisticalMechanics.pdf#page=9", "Paper II"],
    [3, "Exchangeable phases with uniform marginals can retain order.", "TongWorld/FoundationalIdentifiability.lean", "Lean counterexample"],
  ]],
  ["Potts transitions", [
    [0, "Independent bubbles yield Potts coexistence for Q > 2.", "paper/ConfigurationStatisticalMechanics.pdf#page=24", "Paper II"],
    [4, "Find the quenched onset on sparse comparison graphs.", "docs/RESEARCH_NOTES.md#sparse-quenched-critical-point", "Open extensions"],
  ]],
  ["Scale & Geometry", [
    [1, "Diffusion maps recover the circle’s Witten operator under sampling and bandwidth conditions.", "paper/TongWorld.pdf#page=46", "Monograph"],
    [2, "Finite graph spectra test the population prediction.", "experiments/complete_derivation_results.json", "Numerical results"],
    [4, "Derive locality and metric dimension from relational data.", "docs/RESEARCH_NOTES.md#endogenous-spatial-locality-and-metric-dimension", "Open extensions"],
  ]],
  ["Observers & Dynamics", [
    [1, "Reflection positivity and compatible composition yield finite Hilbert and transfer reconstruction.", "TongWorld/EndogenousGeometryAndOS.lean", "Lean source"],
    [3, "Positive cross-time cuts can fail semigroup composition.", "paper/TongWorld.pdf", "Monograph, cross-time obstruction"],
  ]],
  ["Physical Reconstruction", [
    [3, "Equal loop probabilities admit opposite flip eigenvalues.", "TongWorld/QuantumPhaseIdentifiability.lean", "Lean phase witness"],
    [4, "Pass reflection positivity to the continuum and reconstruct Lorentzian dynamics.", "docs/RESEARCH_NOTES.md#continuum-reflection-and-lorentzian-dynamics", "Open extensions"],
  ]],
];

const mapItems = $("#map-items");
const mapFilters = $("#map-filters");
["All", ...statuses].forEach((status, i) => {
  const button = element("button", status);
  button.setAttribute("aria-pressed", String(i === 0));
  button.addEventListener("click", () => {
    for (const candidate of mapFilters.children) candidate.setAttribute("aria-pressed", String(candidate === button));
    for (const section of mapItems.children) {
      const facts = [...section.querySelectorAll("article")];
      facts.forEach((fact) => { fact.hidden = i !== 0 && +fact.dataset.status !== i-1; });
      section.classList.toggle("empty", facts.every((fact) => fact.hidden));
    }
  });
  mapFilters.append(button);
});
for (const [title, facts] of questions) {
  const section = element("li");
  section.append(element("h3", title));
  for (const [status, description, reference, label] of facts) {
    const claim = element("article");
    claim.dataset.status = status;
    const annotation = element("span", statuses[status]);
    annotation.className = "claim-status";
    annotation.dataset.status = status;
    const link = element("a", label);
    link.href = reference.startsWith("paper/") && reference.includes(".pdf")
      ? (localPath ? reference.replace("paper/", "../paper/") : reference.replace("paper/", "./papers/").replace("TongWorld.pdf", "SelectionReconstruction.pdf"))
      : source + reference;
    claim.append(annotation, element("p", description), link);
    section.append(claim);
  }
  mapItems.append(section);
}

const categories = ["Arithmetic Tensor Geometry", "Law & Unification", "Critical & Quenched", "Order & Tournaments",
  "Multiscale & Geometry", "Quantum & Topology", "Observers & Dynamics"];
const query = $("#query");
const family = $("#family");
const pageSize = 25;
let inventory = [];
let matches = [];
let pageIndex = 0;
let familyFilter = "";
for (const category of ["", ...categories]) {
  const button = element("button", category || "All");
  button.type = "button";
  button.disabled = true;
  button.setAttribute("aria-pressed", String(!category));
  button.addEventListener("click", () => {
    familyFilter = category;
    for (const candidate of family.children) {
      candidate.setAttribute("aria-pressed", String(candidate === button));
    }
    filterTheorems();
  });
  family.append(button);
}

function renderResults() {
  const total = matches.length;
  const pages = Math.max(1, Math.ceil(total / pageSize));
  const offset = pageIndex * pageSize;
  const resultList = matches.slice(offset, offset + pageSize).map(({ name, module, line }) => {
    const row = element("li");
    const citation = element("a", name.replace(/^TongWorld\./, ""));
    citation.href = `${source}TongWorld/${module.split("/").map(encodeURIComponent).join("/")}.lean#L${line}`;
    row.append(citation, element("span", `${module}, line ${line}`));
    return row;
  });
  $("#results").replaceChildren(...resultList);
  $("#result-count").textContent = total
    ? `${offset+1}–${Math.min(total, offset+pageSize)} of ${total.toLocaleString("en-US")} theorems`
    : "No theorems match these filters.";
  $("#page").textContent = total ? `Page ${pageIndex+1} of ${pages}` : "";
  $("#previous").disabled = pageIndex === 0;
  $("#next").disabled = pageIndex >= pages-1;
}

function filterTheorems() {
  const terms = query.value.trim().toLowerCase().split(/\s+/).filter(Boolean);
  matches = inventory.filter((row) => (!familyFilter || row.category === familyFilter)
    && terms.every((term) => `${row.name} ${row.module}`.toLowerCase().includes(term)));
  pageIndex = 0;
  renderResults();
}

async function readIndexFile(name) {
  const response = await fetch(`./data/${name}.json`, { cache: "no-cache" });
  if (!response.ok) throw new Error(`HTTP ${response.status}`);
  return response.json();
}

query.disabled = true;
query.value = new URLSearchParams(location.search).get("q") ?? "";
const audit = readIndexFile("summary").catch(() => null);
readIndexFile("theorems")
  .then((rows) => {
    inventory = rows;
    const total = rows.length.toLocaleString("en-US") + " public theorems";
    $("#audit-summary").textContent = total;
    // Some audited modules contain definitions or private results only.
    audit.then((summary) => {
      if (summary?.publicTheorems === rows.length && Number.isInteger(summary.modules)) {
        $("#audit-summary").textContent =
          `${total} across ${summary.modules.toLocaleString("en-US")} Lean modules`;
      }
    });
    query.disabled = false;
    for (const button of family.children) button.disabled = false;
    filterTheorems();
  })
  .catch(() => {
    const link = element("a", "Open the theorem inventory on GitHub.");
    link.href = source + "docs/theorem-inventory.json";
    $("#result-count").replaceChildren("Could not load the theorem index. ", link);
  });

query.addEventListener("input", filterTheorems);
$("#previous").addEventListener("click", () => { pageIndex--; renderResults(); });
$("#next").addEventListener("click", () => { pageIndex++; renderResults(); });
$("#copy").addEventListener("click", async () => {
  try {
    await navigator.clipboard.writeText($("#bibtex").textContent);
    $("#copy-note").textContent = "Copied.";
  } catch {
    $("#bibtex").hidden = false;
    const selection = window.getSelection();
    const range = document.createRange();
    range.selectNodeContents($("#bibtex"));
    selection.removeAllRanges();
    selection.addRange(range);
    $("#copy-note").textContent = "BibTeX selected for copying.";
  }
});
