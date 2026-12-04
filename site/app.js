"use strict";

const $ = (selector) => document.querySelector(selector);
const repo = "https://github.com/tongmd/tongWorld";
const source = `${repo}/blob/main/`;
const TAU = 2 * Math.PI;
const colors = {
  cyan: "#38bdf8", amber: "#f59e0b", coral: "#fb7185", green: "#34d399",
  violet: "#a78bfa", grid: "#25334b", ink: "#f2f5fa", muted: "#a9b8ce", bg: "#0a1120",
};
const lawColors = [colors.cyan, colors.amber, colors.coral, colors.violet, colors.green, "#f0abfc"];
const motion = matchMedia("(prefers-reduced-motion: reduce)");

function element(tag, content) {
  const node = document.createElement(tag);
  if (content !== undefined) node.textContent = content;
  return node;
}

function math(node, tex) {
  if (window.katex) window.katex.render(tex, node, { throwOnError: false, trust: false });
}
document.querySelectorAll("[data-tex]").forEach((node) => math(node, node.dataset.tex));

const localPath = location.protocol === "file:" || location.pathname.startsWith("/site/");
document.querySelectorAll("[data-local]").forEach((node) => {
  if (node instanceof HTMLImageElement) {
    if (localPath) node.src = node.dataset.local;
    else node.addEventListener("error", () => { node.src = node.dataset.local; }, { once: true });
  } else if (localPath) {
    node.href = node.dataset.local;
  }
});

const galleryImages = [...document.querySelectorAll(".gallery-card img")];
const galleryToggle = $("#gallery-play");
let galleryPlaying = !motion.matches;
function updateGallery() {
  galleryToggle.textContent = galleryPlaying ? "Pause animations" : "Play animations";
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
    fields: [["gamma", "Selection strength γ", 1.55, 0, 3, .01],
      ["n", "Number of phases n", 64, 16, 96, 1], ["sigma", "Noise σ", 0, 0, .7, .01]],
    plots: ["Phases on the unit circle", "Exact mean-field free energy"],
    tex: String.raw`V_{\gamma,\sigma}(m)=I(m)-\gamma\log(1+e^{-\sigma^2}m^2)`,
    formula: "Vγ,σ(m) = I(m) − γ log(1 + exp(−σ²) m²)",
    note: "Random-site Metropolis samples the finite Haar ensemble weighted by (1 + exp(−σ²) mₙ²)^(γn). The filled amber point marks the theoretical minimum and the hollow cyan point marks the sample.",
    measures: ["Sample mₙ", "Equilibrium m", "Critical γ"],
  },
  law: {
    fields: [["gamma", "Overlap density γ", 10.5, 0, 14, .01],
      ["b", "Attenuation b", .9, .2, 1, .01], ["q", "Candidate harmonics Q", 4, [2, 3, 4, 6]]],
    plots: ["36 interfaces · harmonic labels", "Dense mean-field equilibrium"],
    tex: String.raw`J=\gamma\log(1+b^2/2),\qquad M_{\mathrm{law}}=\max_j p_j`,
    formula: "J = γ log(1 + b²/2),  Mlaw = maxⱼ pⱼ",
    note: "Random-site heat-bath updates use all unordered pairs with coupling J/36 from independent bubbles. The drawing shows a subset of these pairs. Finite samples can fluctuate or remain metastable. For Q > 2 both endpoints at γc are equilibrium values.",
    measures: ["Sample Mlaw", "Equilibrium Mlaw", "Critical γ", "Sample dominant harmonic"],
  },
  witten: {
    fields: [["h", "Crystallization field h", 2.4, 0, 4, .01],
      ["sign", "Plaquette witness", 1, [[1, "Toric code (+1)"], [-1, "Signed loop witness (−1)"]]]],
    plots: ["Density, potential and ground state", "Plaquette flip on the loop subspace"],
    tex: String.raw`V_{\mathrm{eff}}(\theta)=\frac{h^2}{4}\sin^2\theta-\frac{h}{2}\cos\theta,\qquad \psi_0=\sqrt{\rho_h}`,
    formula: "Veff(θ) = (h²/4) sin²θ − (h/2) cosθ,  ψ₀ = √ρₕ",
    note: "The density is defined with respect to dθ/(2π). The flip swaps |0000⟩ and |1111⟩. The toric-code and signed double-semion loop witnesses are its ±1 eigenvectors. Each acquires a global phase under exp(−itBₚ), with fixed relative sign and identical diagonal probabilities.",
    measures: ["Potential at θ = 0", "Ground energy", "Diagonal probabilities", "Flip eigenvalue"],
  },
};

const left = $("#plot-left").getContext("2d");
const right = $("#plot-right").getContext("2d");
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
      info.append(out);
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
  $("#plot-left-title").textContent = leftTitle;
  $("#plot-right-title").textContent = rightTitle;
  const equation = $("#lab-equation");
  equation.textContent = model.formula;
  math(equation, model.tex);
  $("#lab-note").textContent = model.note;
  $("#measurements").replaceChildren(...model.measures.map((name) => {
    const row = element("div");
    row.append(element("dt", name), element("dd"));
    if (name === "Sample Mlaw") {
      const gauge = element("meter");
      Object.assign(gauge, { min: 0, max: 1, value: 0 });
      gauge.setAttribute("aria-label", "Sample dominant fraction");
      row.append(gauge);
    }
    return row;
  }));
  initializeSample();
}

function switchTab(tab) {
  selected = tab.dataset.model;
  for (const button of tabButtons) {
    button.setAttribute("aria-selected", String(button === tab));
    button.tabIndex = button === tab ? 0 : -1;
  }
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

function paint(ctx) { ctx.clearRect(0, 0, ctx.canvas.width, ctx.canvas.height); }

function path(ctx, points, color, width = 1, dash = []) {
  ctx.beginPath();
  points.forEach(([x, y], i) => i ? ctx.lineTo(x, y) : ctx.moveTo(x, y));
  ctx.strokeStyle = color;
  ctx.lineWidth = width;
  ctx.setLineDash(dash);
  ctx.stroke();
  ctx.setLineDash([]);
}

function dot(ctx, x, y, r, color, hollow = false) {
  ctx.beginPath();
  ctx.arc(x, y, r, 0, TAU);
  ctx.fillStyle = hollow ? colors.bg : color;
  ctx.fill();
  if (hollow) {
    ctx.strokeStyle = color;
    ctx.lineWidth = 1.4;
    ctx.stroke();
  }
}

function text(ctx, content, x, y, color = colors.muted, align = "left", size = 12) {
  ctx.font = `${size}px ui-monospace, monospace`;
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

function chart(ctx, xRange, yRange, xTicks, yTicks, xlabel, ylabel) {
  const area = { x: 50, y: 27, w: 346, h: 209 };
  const X = (x) => area.x + (x-xRange[0]) / (xRange[1]-xRange[0]) * area.w;
  const Y = (y) => area.y + (yRange[1]-y) / (yRange[1]-yRange[0]) * area.h;
  for (const [x, label] of xTicks) {
    path(ctx, [[X(x), area.y], [X(x), area.y + area.h]], colors.grid);
    text(ctx, label, X(x), area.y + area.h + 17, colors.muted, "center");
  }
  for (const [y, label] of yTicks) {
    path(ctx, [[area.x, Y(y)], [area.x + area.w, Y(y)]], colors.grid);
    text(ctx, label, area.x-8, Y(y)+4, colors.muted, "right");
  }
  text(ctx, xlabel, area.x + area.w/2, 273, colors.muted, "center");
  text(ctx, ylabel, area.x, 16);
  return {
    line(values, color, width = 2, dash = []) {
      ctx.save();
      ctx.beginPath();
      ctx.rect(area.x-1, area.y-1, area.w+2, area.h+2);
      ctx.clip();
      path(ctx, values.map(([x, y]) => [X(x), Y(y)]), color, width, dash);
      ctx.restore();
    },
    point(x, y, color, hollow = false) {
      dot(ctx, X(x), Y(y), 12, `${color}22`);
      dot(ctx, X(x), Y(y), 4.5, color, hollow);
    },
  };
}

function readMeasures(...values) {
  $("#measurements").querySelectorAll("dd").forEach((cell, i) => { cell.textContent = values[i]; });
}

function drawCircle() {
  const { gamma, n, sigma } = params;
  const { theta, x, y } = state;
  const b = Math.exp(-sigma*sigma);
  const m = Math.hypot(x, y)/n;
  const eq = circleMinimum(gamma, b);
  const [cx, cy, r] = [210, 136, 105];
  path(left, [[cx-r-12, cy], [cx+r+12, cy]], colors.grid);
  path(left, [[cx, cy-r-12], [cx, cy+r+12]], colors.grid);
  [r/2, r, r+5].forEach((radius) => ring(left, cx, cy, radius));
  for (const angle of theta) {
    const dx = r * Math.cos(angle);
    const dy = -r * Math.sin(angle);
    path(left, [[cx+.74*dx, cy+.74*dy], [cx+dx, cy+dy]], "#38bdf865");
    dot(left, cx+dx, cy+dy, 7, "#38bdf821");
    dot(left, cx+dx, cy+dy, 2.7, colors.cyan);
  }
  const tip = [cx+r*x/n, cy-r*y/n];
  path(left, [[cx, cy], tip], "#f59e0b43", 9);
  path(left, [[cx, cy], tip], colors.amber, 2.7);
  dot(left, ...tip, 4, colors.amber);
  text(left, "unit circle · amber resultant", cx, 274, colors.muted, "center");

  const potential = (s, i) => i - gamma * Math.log1p(b*s*s);
  const maxM = Math.min(.99, Math.max(.93, m + .015));
  const maxV = Math.max(.5, Math.ceil(potential(maxM, rate(maxM))*2)/2);
  const minV = Math.min(-.25, Math.floor(potential(eq, rate(eq))*4)/4 - .02);
  const p = chart(right, [0, maxM], [minV, maxV],
    [0, .2, .4, .6, .8].map((v) => [v, fixed(v, 1)]),
    [-.5, -.25, 0, .5, 1, 1.5, 2].filter((v) => v >= minV && v <= maxV).map((v) => [v, String(v)]),
    "order amplitude m", "Vγ,σ(m)");
  p.line(rateGrid.map(([s, i]) => [s, potential(s, i)]), colors.cyan);
  p.point(eq, potential(eq, rate(eq)), colors.amber);
  if (m <= maxM) p.point(m, potential(m, rate(m)), colors.cyan, true);
  readMeasures(fixed(m, 3), fixed(eq, 3), fixed(1/b, 3));
}

const network = Array.from({ length: 36 }, (_, i) => {
  const angle = TAU*i/36 - Math.PI/2;
  return [210+106*Math.cos(angle), 133+106*Math.sin(angle)];
});

function drawLaw() {
  const { q, b, gamma } = params;
  const beta = Math.log1p(b*b/2);
  const gc = criticalJ(q)/beta;
  const limit = Math.max(14, Math.ceil(gc*1.08));
  const eq = lawFraction(gamma*beta, q);
  const { labels, counts } = state;
  const max = Math.max(...counts);
  ring(left, 210, 133, 106);
  for (let i = 0; i < labels.length; i++) {
    for (const offset of [1, 7, 13]) {
      const j = (i + offset) % labels.length;
      const color = labels[i] === labels[j] ? `${lawColors[labels[i]]}49` : colors.grid;
      path(left, [network[i], network[j]], color, .75);
    }
  }
  network.forEach(([x, y], i) => {
    const color = lawColors[labels[i]];
    dot(left, x, y, 8, `${color}2b`);
    dot(left, x, y, 4, color);
  });
  counts.forEach((count, i) => {
    const x = 210 + (i-(q-1)/2)*51;
    dot(left, x-12, 265, 3.5, lawColors[i]);
    text(left, String(count), x-3, 269, colors.ink);
  });

  const ticks = [0, 1, 2, 3, 4].map((k) => [limit*k/4, String(+(limit*k/4).toFixed(2))]);
  const p = chart(right, [0, limit], [0, 1.05], ticks,
    [0, .25, .5, .75, 1].map((v) => [v, String(v)]), "overlap density γ", "Mlaw");
  const jump = (q-1)/q;
  p.line([[0, 1/q], [gc, 1/q]], colors.cyan);
  const ordered = Array.from({ length: 82 }, (_, i) => {
    if (i === 0) return [gc, jump];
    const g = gc+(limit-gc)*i/81;
    return [g, lawFraction(g*beta, q)];
  });
  p.line(ordered, colors.cyan);
  if (q > 2) p.line([[gc, 1/q], [gc, jump]], colors.coral, 1, [4, 4]);
  p.point(gamma, eq, colors.amber);
  p.point(gamma, max/labels.length, colors.cyan, true);
  $("#measurements meter").value = max/labels.length;
  const dominant = counts.flatMap((count, i) => count === max ? [String(i+1)] : []);
  readMeasures(fixed(max/labels.length, 3), fixed(eq, 3), fixed(gc, 3),
    dominant.length === 1 ? `j* = ${dominant[0]}` : `Tie · ${dominant.join(", ")}`);
}

function drawWitten() {
  const { h, sign } = params;
  const normalizer = bessel(h)[0];
  const ticks = [[-Math.PI, "−π"], [-Math.PI/2, "−π/2"], [0, "0"], [Math.PI/2, "π/2"], [Math.PI, "π"]];
  const p = chart(left, [-Math.PI, Math.PI], [-2.12, 5.1], ticks,
    [-2, 0, 2, 4].map((v) => [v, String(v)]), "phase θ", "value");
  const theta = Array.from({ length: 150 }, (_, i) => TAU*i/149 - Math.PI);
  const density = (t) => Math.exp(h*Math.cos(t))/normalizer;
  p.line(theta.map((t) => [t, density(t)]), colors.green, 2, [4, 4]);
  p.line(theta.map((t) => [t, Math.sqrt(density(t))]), colors.amber);
  p.line(theta.map((t) => [t, h*h/4*Math.sin(t)**2 - h/2*Math.cos(t)]), colors.cyan);
  text(left, "Veff", 270, 16, colors.cyan);
  text(left, "ψ₀", 323, 16, colors.amber);
  text(left, "ρₕ", 367, 16, colors.green);

  const color = sign === 1 ? colors.green : colors.coral;
  text(right, "Bₚ swaps the basis loops", 210, 23, colors.muted, "center");
  text(right, "⇄", 210, 80, colors.muted, "center", 23);
  [116, 304].forEach((x, i) => {
    const square = [[x-27, 50], [x+27, 50], [x+27, 100], [x-27, 100], [x-27, 50]];
    path(right, square, i ? color : colors.muted, 2, i ? [] : [4, 4]);
    text(right, i ? "|1111⟩" : "|0000⟩", x, 125, colors.ink, "center", 15);
    const t = -sign*state.time + (sign < 0 && i ? Math.PI : 0);
    const y = 180;
    const r = 32;
    ring(right, x, y, r);
    path(right, [[x-r, y], [x+r, y]], colors.grid);
    const tip = [x+r*Math.cos(t), y-r*Math.sin(t)];
    path(right, [[x, y], tip], color, 2.2);
    dot(right, ...tip, 3.8, color);
    text(right, "P = 0.50", x, 243, colors.ink, "center");
  });
  text(right, "amplitude phasors under exp(−itBₚ)", 210, 272, colors.muted, "center");
  readMeasures(fixed(-h/2), "0", "0.50 / 0.50", sign === 1 ? "+1" : "−1");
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
    .observe($(".lab-display"));
} else visible = true;
loadModel();
updatePlay();
requestAnimationFrame(frame);

const statuses = ["Rigorously Proved", "Conditional Theorem", "Numerical Evidence", "No-Go / Counterexample", "Open Problem"];
const questions = [
  ["Configuration Typicality", [
    [0, "The homogeneous circle ensemble has a continuous transition at γ = 1 and a quartic critical window.", "paper/ConfigurationStatisticalMechanics.pdf#page=5", "Paper II"],
    [3, "Uniform marginals and exchangeability permit a latent-angle mixture with persistent order.", "TongWorld/FoundationalIdentifiability.lean", "Lean counterexample"],
  ]],
  ["Universal Laws", [
    [0, "Independent bubbles induce the dense Potts interaction, with first-order coexistence for Q > 2.", "paper/ConfigurationStatisticalMechanics.pdf#page=21", "Paper II"],
    [4, "Establish the quenched thermodynamic onset for sparse random comparison graphs.", "docs/RESEARCH_ROADMAP.md#sparse-quenched-critical-point", "Research roadmap"],
  ]],
  ["Scale & Geometry", [
    [1, "On the supplied circle, diffusion-map localization with sampling and bandwidth control gives the Witten operator.", "paper/TongWorld.pdf#page=42", "Monograph"],
    [2, "Finite spectral comparisons test the selected-sample graph generator against its population prediction.", "experiments/complete_derivation_results.json", "Numerical results"],
    [4, "Derive site locality and stable metric dimension from independently defined relational data.", "docs/RESEARCH_ROADMAP.md#endogenous-spatial-locality-and-metric-dimension", "Research roadmap"],
  ]],
  ["Observers & Dynamics", [
    [1, "Positive reflection form and compatible transfer composition support finite Hilbert and transfer reconstruction.", "TongWorld/EndogenousGeometryAndOS.lean", "Lean source"],
    [3, "Two individually positive cross-time cuts can fail semigroup composition.", "paper/TongWorld.pdf", "Monograph · cross-time obstruction"],
  ]],
  ["Physical Reconstruction", [
    [3, "Identical diagonal loop probabilities admit opposite flip eigenvalues.", "TongWorld/QuantumPhaseIdentifiability.lean", "Lean phase witness"],
    [4, "Establish continuum reflection and reconstruct Lorentzian dynamics from a candidate local limit.", "docs/RESEARCH_ROADMAP.md#continuum-reflection-and-lorentzian-dynamics", "Research roadmap"],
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
    const badge = element("span", statuses[status]);
    badge.className = "badge";
    badge.dataset.status = status;
    const link = element("a", label);
    link.href = source + reference;
    claim.append(badge, element("p", description), link);
    section.append(claim);
  }
  mapItems.append(section);
}

const categories = ["Law & Unification", "Critical & Quenched", "Order & Tournaments",
  "Multiscale & Geometry", "Quantum & Topology", "Observers & Dynamics"];
const query = $("#query");
const family = $("#family");
const pageSize = 25;
let inventory = [];
let matches = [];
let pageIndex = 0;
for (const category of categories) {
  const option = element("option", category);
  option.value = category;
  family.append(option);
}

function renderResults() {
  const total = matches.length;
  const pages = Math.max(1, Math.ceil(total / pageSize));
  const offset = pageIndex * pageSize;
  const resultList = matches.slice(offset, offset + pageSize).map(({ name, module, line }) => {
    const row = element("li");
    const citation = element("a", name);
    citation.href = `${source}TongWorld/${encodeURIComponent(module)}.lean#L${line}`;
    row.append(citation, element("span", `${module} · line ${line}`));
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
  matches = inventory.filter((row) => (!family.value || row.category === family.value)
    && terms.every((term) => `${row.name} ${row.module}`.toLowerCase().includes(term)));
  pageIndex = 0;
  renderResults();
}

query.disabled = family.disabled = true;
fetch("./data/theorems.json")
  .then((response) => {
    if (!response.ok) throw new Error(`HTTP ${response.status}`);
    return response.json();
  })
  .then((rows) => {
    inventory = rows;
    query.disabled = family.disabled = false;
    filterTheorems();
  })
  .catch(() => {
    const link = element("a", "Open the theorem inventory on GitHub.");
    link.href = source + "docs/theorem-inventory.json";
    $("#result-count").replaceChildren("Could not load the theorem index. ", link);
  });

query.addEventListener("input", filterTheorems);
family.addEventListener("change", filterTheorems);
$("#previous").addEventListener("click", () => { pageIndex--; renderResults(); });
$("#next").addEventListener("click", () => { pageIndex++; renderResults(); });
$("#copy").addEventListener("click", async () => {
  try {
    await navigator.clipboard.writeText($("#bibtex").textContent);
    $("#copy-note").textContent = "Copied.";
  } catch {
    const selection = window.getSelection();
    const range = document.createRange();
    range.selectNodeContents($("#bibtex"));
    selection.removeAllRanges();
    selection.addRange(range);
    $("#copy-note").textContent = "BibTeX selected for copying.";
  }
});
