// math.js — ナブラ演算子ゲーム 数学エンジン
// AST ベースの記号計算: 微分・積分・極限・線形従属判定

// ---------- AST 構築 ----------
export const C = (v) => ({ t: 'c', v });
export const X = () => ({ t: 'x' });
export const add = (a, b) => simp({ t: 'add', a, b });
export const sub = (a, b) => {
  const nb = neg(b);
  if (nb.t === 'neg') return simp({ t: 'add', a, b: nb.a, minus: true });
  return simp({ t: 'add', a, b: nb });
};
export const mul = (a, b) => simp({ t: 'mul', a, b });
export const div = (a, b) => simp({ t: 'div', a, b });
export const pow = (a, b) => simp({ t: 'pow', a, b });
export const expN = (a) => simp({ t: 'exp', a });
export const sinN = (a) => simp({ t: 'sin', a });
export const cosN = (a) => simp({ t: 'cos', a });
export const logN = (a) => simp({ t: 'log', a });
export const sqrtN = (a) => simp({ t: 'sqrt', a });
export const absN = (a) => simp({ t: 'abs', a });
export const neg = (a) => {
  if (a.t === 'c') return C(-a.v);
  if (a.t === 'neg') return a.a;
  return { t: 'neg', a };
};
export const invN = (f) => ({ t: 'inv', f });

// 構造キー（簡易）
export function key(n) {
  if (!n) return '';
  switch (n.t) {
    case 'c': return `c${n.v}`;
    case 'x': return 'x';
    case 'add': return `(${key(n.a)}+${key(n.b)})`;
    case 'mul': return `(${key(n.a)}*${key(n.b)})`;
    case 'div': return `(${key(n.a)}/${key(n.b)})`;
    case 'pow': return `(${key(n.a)}^${key(n.b)})`;
    case 'exp': return `exp(${key(n.a)})`;
    case 'sin': return `sin(${key(n.a)})`;
    case 'cos': return `cos(${key(n.a)})`;
    case 'log': return `log(${key(n.a)})`;
    case 'sqrt': return `sqrt(${key(n.a)})`;
    case 'abs': return `abs(${key(n.a)})`;
    case 'neg': return `-${key(n.a)}`;
    case 'inv': return `inv(${key(n.f)})`;
    default: return n.t;
  }
}

// ---------- 簡約 ----------
export function simp(n) {
  if (!n) return n;
  // 子を先に簡約（再帰は呼び出し側で保証するが、ここでも浅く処理）
  switch (n.t) {
    case 'c': case 'x': return n;
    case 'neg': {
      const a = n.a;
      if (a.t === 'c') return C(-a.v);
      if (a.t === 'neg') return a.a;
      return n;
    }
    case 'add': {
      const { a, b } = n;
      if (a.t === 'c' && b.t === 'c') return C(a.v + b.v);
      if (a.t === 'c' && a.v === 0) return b;
      if (b.t === 'c' && b.v === 0) return a;
      if (a.t === 'neg') return sub(b, a.a);
      if (b.t === 'neg') return sub(a, b.a);
      if (key(a) === key(b)) return mul(C(2), a);
      // const + mul(const, same) などの簡易結合はしない
      return n;
    }
    case 'mul': {
      const { a, b } = n;
      if (a.t === 'c' && b.t === 'c') return C(a.v * b.v);
      if (a.t === 'c' && a.v === 0) return C(0);
      if (b.t === 'c' && b.v === 0) return C(0);
      if (a.t === 'c' && a.v === 1) return b;
      if (b.t === 'c' && b.v === 1) return a;
      if (a.t === 'c' && a.v === -1) return neg(b);
      if (b.t === 'c' && b.v === -1) return neg(a);
      // x * x^n = x^(n+1) など
      const p1 = asPow(a), p2 = asPow(b);
      if (p1 && p2 && key(p1.base) === key(p2.base)) {
        return pow(p1.base, C(p1.exp + p2.exp));
      }
      // exp(a)*exp(b) = exp(a+b) （a,b が x の倍数のときのみ安全に）
      if (a.t === 'exp' && b.t === 'exp') {
        const ka = linCoeff(a.a), kb = linCoeff(b.a);
        if (ka !== null && kb !== null) return expN(mul(C(ka + kb), X()));
      }
      return n;
    }
    case 'div': {
      const { a, b } = n;
      if (a.t === 'c' && b.t === 'c' && b.v !== 0) return C(a.v / b.v);
      if (a.t === 'c' && a.v === 0) return C(0);
      if (b.t === 'c' && b.v === 1) return a;
      if (b.t === 'c' && b.v === -1) return neg(a);
      if (key(a) === key(b)) return C(1);
      // (x^n)/(x^m) = x^(n-m)
      const p1 = asPow(a), p2 = asPow(b);
      if (p1 && p2 && key(p1.base) === key(p2.base)) {
        return pow(p1.base, C(p1.exp - p2.exp));
      }
      // sqrt(a)/sqrt(a) etc は key 一致で処理済み
      return n;
    }
    case 'pow': {
      const { a, b } = n;
      if (a.t === 'c' && b.t === 'c') {
        const v = Math.pow(a.v, b.v);
        if (Number.isFinite(v)) return C(v);
      }
      if (b.t === 'c' && b.v === 0) return C(1);
      if (b.t === 'c' && b.v === 1) return a;
      if (a.t === 'c' && a.v === 0 && b.t === 'c' && b.v > 0) return C(0);
      if (a.t === 'c' && a.v === 1) return C(1);
      if (a.t === 'pow' && a.b.t === 'c' && b.t === 'c') {
        return pow(a.a, C(a.b.v * b.v));
      }
      // sqrt の pow 表現は sqrt ノードに寄せる: x^(1/2) -> sqrt(x)
      if (b.t === 'c' && b.v === 0.5) return sqrtN(a);
      return n;
    }
    case 'exp': {
      if (n.a.t === 'c') {
        const v = Math.exp(n.a.v);
        if (Number.isFinite(v)) return C(v);
      }
      return n;
    }
    case 'sin': case 'cos': case 'log': case 'sqrt': case 'abs': {
      if (n.a.t === 'c') {
        let v = NaN;
        if (n.t === 'sin') v = Math.sin(n.a.v);
        if (n.t === 'cos') v = Math.cos(n.a.v);
        if (n.t === 'log') v = Math.log(n.a.v);
        if (n.t === 'sqrt') v = Math.sqrt(n.a.v);
        if (n.t === 'abs') v = Math.abs(n.a.v);
        if (Number.isFinite(v)) return C(v);
      }
      if (n.t === 'sqrt' && n.a.t === 'pow' && n.a.b.t === 'c' && n.a.b.v === 2) {
        // sqrt(x^2) はそのまま保持（|x| と等価な評価になる）
        return n;
      }
      return n;
    }
    case 'inv': return n;
    default: return n;
  }
}

// x^n として解釈できる場合 {base, exp} を返す（exp は数値）
function asPow(n) {
  if (n.t === 'x') return { base: X(), exp: 1 };
  if (n.t === 'pow' && n.b.t === 'c') return { base: n.a, exp: n.b.v };
  if (n.t === 'sqrt') return { base: n.a, exp: 0.5 };
  return null;
}

// k*x 形式の係数（なければ null）。x, 2x, -x, (1/2)x など
export function linCoeff(n) {
  if (n.t === 'x') return 1;
  if (n.t === 'c') return null;
  if (n.t === 'neg') { const k = linCoeff(n.a); return k === null ? null : -k; }
  if (n.t === 'mul') {
    if (n.a.t === 'c' && n.b.t === 'x') return n.a.v;
    if (n.b.t === 'c' && n.a.t === 'x') return n.b.v;
    if (n.a.t === 'c') { const k = linCoeff(n.b); return k === null ? null : n.a.v * k; }
    if (n.b.t === 'c') { const k = linCoeff(n.a); return k === null ? null : n.b.v * k; }
  }
  if (n.t === 'div' && n.b.t === 'c') { const k = linCoeff(n.a); return k === null ? null : k / n.b.v; }
  return null;
}

// ---------- 評価 ----------
export function evalN(n, x) {
  try {
    switch (n.t) {
      case 'c': return n.v;
      case 'x': return x;
      case 'add': return evalN(n.a, x) + evalN(n.b, x);
      case 'mul': return evalN(n.a, x) * evalN(n.b, x);
      case 'div': return evalN(n.a, x) / evalN(n.b, x);
      case 'pow': return Math.pow(evalN(n.a, x), evalN(n.b, x));
      case 'exp': return Math.exp(evalN(n.a, x));
      case 'sin': return Math.sin(evalN(n.a, x));
      case 'cos': return Math.cos(evalN(n.a, x));
      case 'log': return Math.log(evalN(n.a, x));
      case 'sqrt': return Math.sqrt(evalN(n.a, x));
      case 'abs': return Math.abs(evalN(n.a, x));
      case 'neg': return -evalN(n.a, x);
      case 'inv': return evalInv(n.f, x);
      default: return NaN;
    }
  } catch { return NaN; }
}

// 逆関数の数値評価: f(t)=y を解く
function evalInv(f, y) {
  if (!Number.isFinite(y)) return NaN;
  // 単調性を判定
  const dir = monotonicDir(f);
  if (dir === 0) return NaN;
  // 探索範囲
  let lo = -20, hi = 20;
  let flo = evalN(f, lo), fhi = evalN(f, hi);
  if (!Number.isFinite(flo) || !Number.isFinite(fhi)) {
    // 範囲を縮める
    for (let t = -10; t <= 10; t += 1) {
      const v = evalN(f, t);
      if (Number.isFinite(v)) { lo = t; flo = v; break; }
    }
    for (let t = 10; t >= -10; t -= 1) {
      const v = evalN(f, t);
      if (Number.isFinite(v)) { hi = t; fhi = v; break; }
    }
  }
  if (!Number.isFinite(flo) || !Number.isFinite(fhi)) return NaN;
  // y が範囲外なら NaN（逆関数の定義域外）
  const ymin = Math.min(flo, fhi), ymax = Math.max(flo, fhi);
  if (y < ymin - 1e-9 || y > ymax + 1e-9) return NaN;
  // 二分法
  for (let i = 0; i < 80; i++) {
    const mid = (lo + hi) / 2;
    const fm = evalN(f, mid);
    if (!Number.isFinite(fm)) return NaN;
    if (dir > 0) { if (fm < y) lo = mid; else hi = mid; }
    else { if (fm > y) lo = mid; else hi = mid; }
  }
  return (lo + hi) / 2;
}

// 単調方向: 1=増加, -1=減少, 0=不明/非単調
export function monotonicDir(f) {
  const xs = [];
  for (let x = -5; x <= 5.001; x += 0.5) xs.push(x);
  const vals = xs.map(x => evalN(f, x)).filter(v => Number.isFinite(v));
  if (vals.length < 5) return 0;
  let inc = true, dec = true;
  for (let i = 1; i < vals.length; i++) {
    if (!(vals[i] > vals[i - 1] + 1e-12)) inc = false;
    if (!(vals[i] < vals[i - 1] - 1e-12)) dec = false;
  }
  if (inc) return 1;
  if (dec) return -1;
  // 導関数の符号で判定（1/x のような不連続単調）
  let pos = 0, negS = 0;
  for (const x of xs) {
    const h = 1e-5;
    const fp = evalN(f, x + h), fm = evalN(f, x - h);
    if (!Number.isFinite(fp) || !Number.isFinite(fm)) continue;
    const d = (fp - fm) / (2 * h);
    if (d > 1e-9) pos++; else if (d < -1e-9) negS++;
  }
  if (pos > 0 && negS === 0) return 1;
  if (negS > 0 && pos === 0) return -1;
  return 0;
}

// ---------- LaTeX ----------
const isNum = (x) => x.t === 'c';
const asFactorList = (n) => (n.t === 'mul' ? [...asFactorList(n.a), ...asFactorList(n.b)] : [n]);
const asTermList = (n) => (n.t === 'add' ? [...asTermList(n.a), ...asTermList(n.b)] : [n]);

const rank = (f) => {
  if (f.t === 'c') return 0;
  if (f.t === 'x') return 1;
  if (f.t === 'pow' && f.a.t === 'x') return 1;
  if (f.t === 'exp') return 3;
  if (f.t === 'sin' || f.t === 'cos') return 4;
  if (f.t === 'log' || f.t === 'sqrt') return 4;
  if (f.t === 'inv') return 5;
  return 6;
};

function wrapIfSum(n, s) {
  return (n.t === 'add' || (n.t === 'neg' && n.a.t === 'add')) ? `\\left(${s}\\right)` : s;
}

function powLatex(n) {
  const base = toLatex(n.a);
  const exp = toLatex(n.b);
  const plain = n.a.t === 'x' || n.a.t === 'c';
  return plain ? `${base}^{${exp}}` : `\\left(${base}\\right)^{${exp}}`;
}

function mulLatex(n) {
  const factors = asFactorList(n);
  let coeff = 1;
  const rest = [];
  for (const f of factors) {
    if (f.t === 'c') coeff *= f.v;
    else if (f.t === 'neg') { coeff *= -1; rest.push(f.a); }
    else rest.push(f);
  }
  if (coeff === 0) return '0';
  rest.sort((a, b) => rank(a) - rank(b));
  const parts = [];
  for (const f of rest) {
    const t = f.t === 'add' ? `\\left(${toLatex(f)}\\right)` : toLatex(f);
    parts.push({ t, sep: f.t === 'exp' || f.t === 'sin' || f.t === 'cos' || f.t === 'log' ? '\\,' : '' });
  }
  let out = '';
  let sign = coeff < 0 ? '-' : '';
  const ac = Math.abs(coeff);
  if (ac !== 1 || parts.length === 0) out += String(ac);
  parts.forEach((p, i) => {
    if (i === 0) out += (out ? '\\,' : '') + p.t;
    else out += p.sep + p.t;
  });
  return sign + out;
}

function addLatex(n) {
  const terms = asTermList(n);
  let out = '';
  terms.forEach((term, i) => {
    let sign = 1;
    let t = term;
    if (t.t === 'neg') { sign = -1; t = t.a; }
    else if (t.t === 'c' && t.v < 0) { sign = -1; t = C(-t.v); }
    else if (t.t === 'mul') {
      const fs = asFactorList(t);
      if (fs[0].t === 'c' && fs[0].v < 0) {
        sign = -1;
        const pos = C(-fs[0].v);
        t = fs.length === 2 ? mul(pos, fs[1]) : simp({ t: 'mul', a: pos, b: fs.slice(1).reduce((a, b) => ({ t: 'mul', a, b })) });
      } else if (fs[0].t === 'neg') {
        sign = -1;
        t = simp({ t: 'mul', a: neg(fs[0].a), b: fs.slice(1).reduce((a, b) => ({ t: 'mul', a, b })) });
      }
    }
    let s = toLatex(t);
    s = wrapIfSum(t, s);
    if (i === 0) out += (sign < 0 ? '-' : '') + s;
    else out += (sign < 0 ? '-' : '+') + s;
  });
  return out;
}

export function toLatex(n) {
  if (!n) return '';
  switch (n.t) {
    case 'c': {
      const v = n.v;
      if (Number.isInteger(v) && Math.abs(v) < 1e12) return `${v}`;
      const frac = toFraction(v);
      if (frac) return frac;
      return `${Math.round(v * 10000) / 10000}`;
    }
    case 'x': return 'x';
    case 'add': return addLatex(n);
    case 'mul': return mulLatex(n);
    case 'div': {
      const num = n.a.t === 'add' ? `\\left(${toLatex(n.a)}\\right)` : toLatex(n.a);
      return `\\frac{${num}}{${toLatex(n.b)}}`;
    }
    case 'pow': return powLatex(n);
    case 'exp': {
      const a = n.a;
      if (a.t === 'x') return 'e^{x}';
      const k = linCoeff(a);
      if (k !== null) {
        if (k === 1) return 'e^{x}';
        if (k === -1) return 'e^{-x}';
        return `e^{${mulLatex({ t: 'mul', a: C(k), b: X() })}}`;
      }
      return `e^{${toLatex(a)}}`;
    }
    case 'sin': return `\\sin ${wrap(toLatex(n.a))}`;
    case 'cos': return `\\cos ${wrap(toLatex(n.a))}`;
    case 'log': {
      if (n.a.t === 'abs') return `\\log ${toLatex(n.a)}`;
      return `\\log ${wrap(toLatex(n.a))}`;
    }
    case 'sqrt': return `\\sqrt{${toLatex(n.a)}}`;
    case 'abs': return `\\left|${toLatex(n.a)}\\right|`;
    case 'neg': return `-${wrapIfSum(n.a, toLatex(n.a))}`;
    case 'inv': return `\\left(${toLatex(n.f)}\\right)^{-1}`;
    default: return '?';
  }
}

function wrap(s) {
  if (s === 'x') return 'x';
  if (/^[a-zA-Z0-9^{}]+$/.test(s)) return s;
  if (/^(-|\\frac\{[^{}]+\}\{[^{}]+\}|\\sqrt\{[^{}]+\})$/.test(s)) return s;
  return `\\left(${s}\\right)`;
}

function toFraction(v) {
  const candidates = [[1,2],[1,3],[2,3],[1,4],[3,4],[1,5],[2,5],[3,5],[4,5],[1,6],[5,6],[1,8],[3,8],[5,8],[7,8]];
  for (const [p,q] of candidates) {
    if (Math.abs(v - p/q) < 1e-9) return `\\frac{${p}}{${q}}`;
    if (Math.abs(v + p/q) < 1e-9) return `-\\frac{${p}}{${q}}`;
  }
  for (let q = 2; q <= 12; q++) {
    const p = Math.round(v * q);
    if (p !== 0 && Math.abs(v - p/q) < 1e-9 && Math.abs(p) < 60) {
      const g = gcd(Math.abs(p), q);
      return `\\frac{${p / g}}{${q / g}}`;
    }
  }
  return null;
}
function gcd(a, b) { return b === 0 ? a : gcd(b, a % b); }

// ---------- 微分 ----------
export function derivative(n) {
  switch (n.t) {
    case 'c': return C(0);
    case 'x': return C(1);
    case 'add': return add(derivative(n.a), derivative(n.b));
    case 'mul': return add(mul(derivative(n.a), n.b), mul(n.a, derivative(n.b)));
    case 'div': return div(sub(mul(derivative(n.a), n.b), mul(n.a, derivative(n.b))), pow(n.b, C(2)));
    case 'pow': {
      // a^b の一般形
      // d = a^b * (db*log a + b*da/a)
      const da = derivative(n.a), db = derivative(n.b);
      if (n.b.t === 'c') {
        const k = n.b.v;
        if (k === 0) return C(0);
        return mul(mul(C(k), pow(n.a, C(k - 1))), da);
      }
      if (n.a.t === 'c') {
        // c^b = exp(b log c)
        return mul(mul(pow(n.a, n.b), logN(n.a)), db);
      }
      return mul(pow(n.a, n.b), add(mul(db, logN(n.a)), mul(n.b, div(da, n.a))));
    }
    case 'exp': return mul(expN(n.a), derivative(n.a));
    case 'sin': return mul(cosN(n.a), derivative(n.a));
    case 'cos': return mul(neg(sinN(n.a)), derivative(n.a));
    case 'log': return div(derivative(n.a), n.a);
    case 'sqrt': return div(derivative(n.a), mul(C(2), sqrtN(n.a)));
    case 'abs': {
      // d|a| = a/|a| * da
      return mul(div(n.a, absN(n.a)), derivative(n.a));
    }
    case 'neg': return neg(derivative(n.a));
    case 'inv': {
      // (f^{-1})' = 1 / f'(f^{-1}(x))
      const df = derivative(n.f);
      const composed = substitute(df, invN(n.f));
      return div(C(1), composed);
    }
    default: return C(0);
  }
}

// x を repl で置換
export function substitute(n, repl) {
  switch (n.t) {
    case 'c': return n;
    case 'x': return repl;
    case 'add': return add(substitute(n.a, repl), substitute(n.b, repl));
    case 'mul': return mul(substitute(n.a, repl), substitute(n.b, repl));
    case 'div': return div(substitute(n.a, repl), substitute(n.b, repl));
    case 'pow': return pow(substitute(n.a, repl), substitute(n.b, repl));
    case 'exp': return expN(substitute(n.a, repl));
    case 'sin': return sinN(substitute(n.a, repl));
    case 'cos': return cosN(substitute(n.a, repl));
    case 'log': return logN(substitute(n.a, repl));
    case 'sqrt': return sqrtN(substitute(n.a, repl));
    case 'abs': return absN(substitute(n.a, repl));
    case 'neg': return neg(substitute(n.a, repl));
    case 'inv': return invN(substitute(n.f, repl));
    default: return n;
  }
}

// ---------- 積分（初等関数のみ。できなければ null） ----------
export function integrate(n) {
  // 簡約済み前提
  switch (n.t) {
    case 'c': return mul(C(n.v), X());
    case 'x': return div(pow(X(), C(2)), C(2));
    case 'add': {
      const ia = integrate(n.a), ib = integrate(n.b);
      if (ia === null || ib === null) return null;
      return add(ia, ib);
    }
    case 'neg': { const i = integrate(n.a); return i === null ? null : neg(i); }
    case 'mul': {
      // const * f
      if (n.a.t === 'c') { const i = integrate(n.b); return i === null ? null : mul(C(n.a.v), i); }
      if (n.b.t === 'c') { const i = integrate(n.a); return i === null ? null : mul(C(n.b.v), i); }
      // poly * exp(kx) / sin / cos は部分積分
      const r = integratePolyTrig(n);
      if (r !== null) return r;
      // x * (1/x) = 1 などは簡約で処理済みのはず
      return null;
    }
    case 'div': {
      if (n.b.t === 'c') { const i = integrate(n.a); return i === null ? null : div(i, n.b); }
      if (n.a.t === 'c') {
        // c / x^n
        const p = asPow(n.b);
        if (p && key(p.base) === 'x') {
          const k = p.exp;
          if (k === 1) return mul(C(n.a.v), logN(absN(X())));
          return mul(C(n.a.v), div(pow(X(), C(1 - k)), C(1 - k)));
        }
        // c / exp(kx) = c e^{-kx}
        if (n.b.t === 'exp') {
          const k = linCoeff(n.b.a);
          if (k !== null && k !== 0) return mul(C(n.a.v / -k), expN(mul(C(-k), X())));
        }
        return null;
      }
      // (poly)/(x^n) は mul(poly, x^{-n}) として扱う
      const p = asPow(n.b);
      if (p && key(p.base) === 'x') {
        return integrate(mul(n.a, pow(X(), C(-p.exp))));
      }
      return null;
    }
    case 'pow': {
      const p = asPow(n);
      if (p && key(p.base) === 'x') {
        const k = p.exp;
        if (k === -1) return logN(absN(X()));
        return div(pow(X(), C(k + 1)), C(k + 1));
      }
      // (x^n)^m は簡約済みのはず
      return null;
    }
    case 'exp': {
      const k = linCoeff(n.a);
      if (k !== null && k !== 0) return div(expN(n.a), C(k));
      return null;
    }
    case 'sin': {
      const k = linCoeff(n.a);
      if (k !== null && k !== 0) return div(neg(cosN(n.a)), C(k));
      return null;
    }
    case 'cos': {
      const k = linCoeff(n.a);
      if (k !== null && k !== 0) return div(sinN(n.a), C(k));
      return null;
    }
    case 'log': {
      // ∫ log x = x log x - x ; ∫ log|x| も同様
      if (key(n.a) === 'x') return sub(mul(X(), logN(X())), X());
      if (n.a.t === 'abs' && key(n.a.a) === 'x') return sub(mul(X(), logN(absN(X()))), X());
      return null;
    }
    case 'sqrt': {
      if (key(n.a) === 'x') return mul(C(2/3), pow(X(), C(1.5)));
      const p = asPow(n.a);
      if (p && key(p.base) === 'x') {
        const k = p.exp / 2;
        if (k === -1) return mul(C(2), logN(absN(X())));
        return mul(C(1 / (k + 1)), pow(X(), C(k + 1)));
      }
      if (n.a.t === 'pow' && n.a.b.t === 'c' && n.a.b.v === 2 && key(n.a.a) === 'x') {
        // ∫|x| = x|x|/2
        return div(mul(X(), absN(X())), C(2));
      }
      return null;
    }
    case 'abs': {
      // ∫|x| = x|x|/2
      if (key(n.a) === 'x') return div(mul(X(), absN(X())), C(2));
      return null;
    }
    case 'inv': return null;
    default: return null;
  }
}

// poly * exp/sin/cos の部分積分
function integratePolyTrig(n) {
  // n = A * B の形を分解
  const factors = flattenMul(n);
  if (factors.length < 2) return null;
  // 一つが exp(kx)/sin(kx)/cos(kx)、残りが多項式（x^n の和）か判定
  let trigIdx = -1, trigKind = null, k = null;
  for (let i = 0; i < factors.length; i++) {
    const f = factors[i];
    if (f.t === 'exp') { const kk = linCoeff(f.a); if (kk !== null) { trigIdx = i; trigKind = 'exp'; k = kk; break; } }
    if (f.t === 'sin') { const kk = linCoeff(f.a); if (kk !== null) { trigIdx = i; trigKind = 'sin'; k = kk; break; } }
    if (f.t === 'cos') { const kk = linCoeff(f.a); if (kk !== null) { trigIdx = i; trigKind = 'cos'; k = kk; break; } }
  }
  if (trigIdx < 0) return null;
  const polyFactors = factors.filter((_, i) => i !== trigIdx);
  // 多項式部分を x^n の和として展開
  const polyTerms = expandPoly(polyFactors);
  if (polyTerms === null) return null;
  let result = null;
  for (const [coeff, deg] of polyTerms) {
    const term = integrateXnTrig(deg, trigKind, k);
    if (term === null) return null;
    const scaled = mul(C(coeff), term);
    result = result === null ? scaled : add(result, scaled);
  }
  return result;
}
function flattenMul(n) {
  if (n.t === 'mul') return [...flattenMul(n.a), ...flattenMul(n.b)];
  return [n];
}
// 多項式を [[coeff, deg], ...] に展開。できなければ null
function expandPoly(factors) {
  let terms = [[1, 0]];
  for (const f of factors) {
    const ft = polyTermsOf(f);
    if (ft === null) return null;
    const next = [];
    for (const [c1, d1] of terms) for (const [c2, d2] of ft) next.push([c1 * c2, d1 + d2]);
    terms = next;
  }
  return terms;
}
function polyTermsOf(f) {
  if (f.t === 'c') return [[f.v, 0]];
  if (f.t === 'x') return [[1, 1]];
  if (f.t === 'pow' && f.b.t === 'c' && key(f.a) === 'x' && Number.isInteger(f.b.v) && f.b.v >= 0) return [[1, f.b.v]];
  if (f.t === 'add') {
    const a = polyTermsOf(f.a), b = polyTermsOf(f.b);
    if (a === null || b === null) return null;
    return [...a, ...b];
  }
  if (f.t === 'neg') { const a = polyTermsOf(f.a); return a === null ? null : a.map(([c,d]) => [-c,d]); }
  if (f.t === 'div' && f.b.t === 'c') { const a = polyTermsOf(f.a); return a === null ? null : a.map(([c,d]) => [c / f.b.v, d]); }
  return null;
}
// ∫ x^n * trig(kx) dx
function integrateXnTrig(nDeg, kind, k) {
  if (k === 0) return null;
  const xk = mul(C(k), X());
  if (kind === 'exp') {
    // ∫ x^n e^{kx} = x^n e^{kx}/k - (n/k)∫ x^{n-1} e^{kx}
    if (nDeg === 0) return div(expN(xk), C(k));
    const prev = integrateXnTrig(nDeg - 1, 'exp', k);
    if (prev === null) return null;
    return sub(div(mul(pow(X(), C(nDeg)), expN(xk)), C(k)), mul(C(nDeg / k), prev));
  }
  if (kind === 'sin') {
    // ∫ x^n sin(kx) = -x^n cos(kx)/k + (n/k)∫ x^{n-1} cos(kx)
    if (nDeg === 0) return div(neg(cosN(xk)), C(k));
    const prev = integrateXnTrig(nDeg - 1, 'cos', k);
    if (prev === null) return null;
    return add(div(neg(mul(pow(X(), C(nDeg)), cosN(xk))), C(k)), mul(C(nDeg / k), prev));
  }
  if (kind === 'cos') {
    // ∫ x^n cos(kx) = x^n sin(kx)/k - (n/k)∫ x^{n-1} sin(kx)
    if (nDeg === 0) return div(sinN(xk), C(k));
    const prev = integrateXnTrig(nDeg - 1, 'sin', k);
    if (prev === null) return null;
    return sub(div(mul(pow(X(), C(nDeg)), sinN(xk)), C(k)), mul(C(nDeg / k), prev));
  }
  return null;
}

// ---------- 判定ユーティリティ ----------
export function isZeroFunc(n) {
  if (n.t === 'c' && n.v === 0) return true;
  const xs = [-3, -2, -1.5, -0.7, -0.3, 0.3, 0.7, 1.5, 2, 3, 0.5, -1.2, 2.5];
  let defined = 0;
  for (const x of xs) {
    const v = evalN(n, x);
    if (!Number.isFinite(v)) continue;
    defined++;
    if (Math.abs(v) > 1e-9) return false;
  }
  return defined >= 5;
}
export function isConstFunc(n) {
  if (n.t === 'c') return true;
  // AST に x が含まれなければ定数
  if (!containsVar(n)) return true;
  const xs = [-2, -1, 0.5, 1, 2, 3];
  const vals = xs.map(x => evalN(n, x)).filter(v => Number.isFinite(v));
  if (vals.length < 3) return false;
  return vals.every(v => Math.abs(v - vals[0]) < 1e-9);
}
function containsVar(n) {
  if (!n) return false;
  if (n.t === 'x') return true;
  if (n.t === 'c') return false;
  if (n.t === 'inv') return containsVar(n.f);
  return Object.values(n).some(v => v && typeof v === 'object' && containsVar(v));
}

// 線形従属（定数倍）判定
export function areProportional(f, g) {
  const xs = [-3, -2.2, -1.7, -1.1, -0.6, -0.35, 0.35, 0.6, 1.1, 1.7, 2.2, 3, -2.7, 0.9, -0.9, 2.7];
  let ratio = null;
  for (const x of xs) {
    const fv = evalN(f, x), gv = evalN(g, x);
    const fDef = Number.isFinite(fv), gDef = Number.isFinite(gv);
    if (!fDef && !gDef) continue;
    if (fDef !== gDef) return false; // 定義域が異なる
    if (Math.abs(gv) < 1e-10) {
      if (Math.abs(fv) > 1e-8) return false;
      continue;
    }
    const r = fv / gv;
    if (!Number.isFinite(r)) return false;
    if (ratio === null) ratio = r;
    else if (Math.abs(r - ratio) > 1e-6 * Math.max(1, Math.abs(ratio))) return false;
  }
  if (ratio === null) return false;
  if (Math.abs(ratio) < 1e-12) return false; // f が 0
  return true;
}

// 場内の従属ペアを探す
export function findDependentPair(field) {
  for (let i = 0; i < field.length; i++) {
    for (let j = i + 1; j < field.length; j++) {
      if (areProportional(field[i], field[j])) return [i, j];
    }
  }
  return null;
}

// ---------- 反則判定 ----------
const SAMPLE_X = [];
for (let x = -5; x <= 5.001; x += 0.25) { if (Math.abs(x) > 1e-9) SAMPLE_X.push(x); }

export function sqrtFoul(n) {
  for (const x of SAMPLE_X) {
    const v = evalN(n, x);
    if (!Number.isFinite(v)) continue;
    if (v < -1e-9) return { foul: true, reason: '平方根の中が負になる点があります（実数の範囲で定義できません）' };
  }
  return { foul: false };
}
export function logFoul(n) {
  for (const x of SAMPLE_X) {
    const v = evalN(n, x);
    if (!Number.isFinite(v)) continue;
    if (v < -1e-9) return { foul: true, reason: '対数の中が負になる点があります（実数の範囲で定義できません）' };
    // 0 は孤立点なら許容（サンプルで 0 近傍のみなら許容）。広い区間で 0 以下なら反則
  }
  // 0 が広く存在するかチェック: 連続した 3 点以上で <=0 なら反則
  let run = 0;
  for (const x of SAMPLE_X) {
    const v = evalN(n, x);
    if (Number.isFinite(v) && v <= 1e-9) { run++; if (run >= 3) return { foul: true, reason: '対数の中が 0 以下になる区間があります' }; }
    else run = 0;
  }
  return { foul: false };
}
export function inverseFoul(n) {
  if (n.t === 'c') return { foul: true, reason: '定数関数に逆関数は存在しません' };
  const dir = monotonicDir(n);
  if (dir === 0) return { foul: true, reason: '単調でなく逆関数が存在しません' };
  return { foul: false };
}

// ---------- 極限 ----------
// 数値的・漸近的に極限を判定する。
// 返り値: {type:'finite', value} | {type:'diverge'} | {type:'foul', reason}

function tailValues(n, samples) {
  const out = [];
  for (const x of samples) {
    const v = evalN(n, x);
    out.push(v);
  }
  return out;
}

// 幾何的に縮む差分から極限値を外挿
function extrapolate(vals) {
  const n = vals.length;
  const a = vals[n - 3], b = vals[n - 2], c = vals[n - 1];
  if (![a, b, c].every(Number.isFinite)) return null;
  const d1 = b - a, d2 = c - b;
  const scale = Math.max(1e-12, Math.abs(c), Math.abs(b), Math.abs(a));
  if (Math.abs(d2) > 0.5 * Math.abs(d1) + 1e-15) return null; // 収縮していない
  const r = Math.abs(d1) < 1e-15 ? 0 : d2 / d1;
  if (!(r > 0 && r < 0.9)) return null;
  const L = c + d2 * r / (1 - r);
  if (Math.abs(L - c) > 1e-2 * scale + 1e-9) return null;
  return L;
}

// 尾部で振動しているか（符号反転や上下動が消えない）
function isOscillating(vals) {
  let signFlip = 0;
  for (let i = 1; i < vals.length; i++) {
    if (Number.isFinite(vals[i]) && Number.isFinite(vals[i - 1]) && vals[i] * vals[i - 1] < 0) signFlip++;
  }
  const finite = vals.filter(Number.isFinite);
  if (finite.length < 3) return false;
  const lo = Math.min(...finite), hi = Math.max(...finite);
  const amp = hi - lo;
  const mag = Math.max(Math.abs(lo), Math.abs(hi), 1e-12);
  if (signFlip >= 1 && amp > 1e-3) return true;
  return amp > 0.05 * mag && amp > 1e-3;
}

function limitAtInfinity(n, sign) {
  // 3 段階のスケールで観測（オーバーフローも発散とみなす）
  const bases = [1e2, 1e4, 1e6, 1e8];
  const xs = bases.map(b => b * sign);
  const vals = tailValues(n, xs);
  const finiteVals = vals.filter(Number.isFinite);
  if (finiteVals.length === 0) return { type: 'diverge' };
  if (vals.some(v => Number.isNaN(v) || v === undefined)) {
    return { type: 'foul', reason: '定義域外の値に近づく極限です' };
  }
  const hasInf = vals.some(v => v === Infinity || v === -Infinity);
  if (hasInf) {
    const lastInf = [...vals].reverse().find(v => !Number.isFinite(v));
    // 有限値に収束しつつ途中で発散はあり得ないので発散扱い
    return { type: 'diverge', sign: lastInf > 0 ? 1 : -1 };
  }
  const last = vals[vals.length - 1];
  // 明らかな発散
  if (Math.abs(last) > 1e6) return { type: 'diverge', sign: last > 0 ? 1 : -1 };
  // 発散トレンド: 絶対値が単調増加し、最後の 2 段階で大きく伸びている
  const mags = vals.map(Math.abs);
  let monoGrow = true;
  for (let i = 1; i < mags.length; i++) if (!(mags[i] > mags[i - 1] * 1.0000001)) monoGrow = false;
  if (monoGrow && mags[3] > mags[2] * 1.5) return { type: 'diverge', sign: last > 0 ? 1 : -1 };
  const L = extrapolate(vals);
  if (L !== null) {
    if (isOscillating(vals) && Math.abs(last) > 1e-3) {
      // 値がばらついているなら振動
      const spread = Math.max(...vals) - Math.min(...vals);
      if (spread > 0.05 * Math.max(1, Math.abs(L))) {
        return { type: 'foul', reason: '関数が振動し極限が存在しません' };
      }
    }
    return { type: 'finite', value: Math.abs(L) < 1e-9 ? 0 : L };
  }
  if (isOscillating(vals)) return { type: 'foul', reason: '関数が振動し極限が存在しません' };
  // 緩やかな収束の最終手段
  if (Math.abs(last - vals[2]) < 1e-6 * Math.max(1, Math.abs(last))) {
    return { type: 'finite', value: Math.abs(last) < 1e-6 ? 0 : last };
  }
  return { type: 'foul', reason: '極限が存在しません' };
}

// x→0 付近を密にサンプルして振動を検出
function oscillatesNearZero(n, sign) {
  const vals = [];
  for (let k = 0; k <= 36; k++) vals.push(evalN(n, sign * Math.pow(10, -k / 6)));
  const finite = vals.filter((v) => Number.isFinite(v));
  if (finite.length < 10) return false;
  const scale = Math.max(1e-9, ...finite.map(Math.abs));
  const tail = finite.slice(-14);
  const amp = Math.max(...tail) - Math.min(...tail);
  return amp > 1e-3 * scale + 1e-9;
}

function limitAtZero(n) {
  if (oscillatesNearZero(n, 1) || oscillatesNearZero(n, -1)) {
    return { type: 'foul', reason: '関数が振動し極限が存在しません' };
  }
  const pos = limitOneSide(n, 1);
  const neg = limitOneSide(n, -1);
  if (pos.foul && neg.foul) return { type: 'foul', reason: '定義域外の値に近づく極限です' };
  if (pos.foul) return neg.result;
  if (neg.foul) return pos.result;
  const rp = pos.result, rn = neg.result;
  if (rp.type === 'diverge' && rn.type === 'diverge') {
    if (rp.sign === rn.sign) return rp;
    return { type: 'foul', reason: '左右で発散の符号が異なり極限が存在しません' };
  }
  if (rp.type === 'finite' && rn.type === 'finite') {
    const tol = 1e-5 * Math.max(1, Math.abs(rp.value), Math.abs(rn.value)) + 1e-7;
    if (Math.abs(rp.value - rn.value) < tol) return { type: 'finite', value: (rp.value + rn.value) / 2 };
    return { type: 'foul', reason: '左右極限が異なり極限が存在しません' };
  }
  return { type: 'foul', reason: '極限が存在しません' };
}

function limitOneSide(n, sign) {
  const vals = [];
  for (let i = 0; i < 6; i++) vals.push(evalN(n, sign * Math.pow(10, -i)));
  if (vals.some(v => Number.isNaN(v) || v === undefined)) return { foul: true };
  if (vals.some(v => v === Infinity || v === -Infinity)) {
    const last = vals[vals.length - 1];
    return { result: { type: 'diverge', sign: (vals[vals.length - 2] || last) > 0 ? 1 : -1 } };
  }
  const last = vals[vals.length - 1];
  if (Math.abs(last) > 1e6) return { result: { type: 'diverge', sign: last > 0 ? 1 : -1 } };
  const L = extrapolate(vals);
  const spread = Math.max(...vals) - Math.min(...vals);
  const scale = Math.max(1e-12, ...vals.map(Math.abs));
  if (spread > 0.08 * scale + 1e-6) {
    // 収縮しないばらつきは振動とみなす
    if (L === null || Math.abs(L - last) > 0.05 * scale + 1e-6) {
      return { result: { type: 'foul', reason: '関数が振動し極限が存在しません' } };
    }
  }
  if (L !== null) return { result: { type: 'finite', value: Math.abs(L) < 1e-8 ? 0 : L } };
  if (Math.abs(vals[4]) > 1e4 && Math.abs(vals[5]) > Math.abs(vals[4]) * 1.2) {
    return { result: { type: 'diverge', sign: last > 0 ? 1 : -1 } };
  }
  // 単調増加で発散
  const magsAbs = vals.map(Math.abs);
  let mono = true;
  for (let i = 1; i < magsAbs.length; i++) if (!(magsAbs[i] >= magsAbs[i - 1] * 0.999)) mono = false;
  if (mono && magsAbs[magsAbs.length - 1] > 1e3) return { result: { type: 'diverge', sign: last > 0 ? 1 : -1 } };
  if (Math.abs(vals[vals.length - 2] - last) < 1e-3 * Math.max(1, Math.abs(last))) {
    return { result: { type: 'finite', value: Math.abs(last) < 1e-6 ? 0 : last } };
  }
  return { result: { type: 'foul', reason: '関数が振動し極限が存在しません' } };
}

export function estimateLimit(n, point) {
  if (isConstFunc(n)) {
    const v = evalN(n, 1);
    if (Number.isFinite(v)) return { type: 'finite', value: v };
    return { type: 'foul', reason: '定義できません' };
  }
  if (point === 'pinf' || point === 'inf') return limitAtInfinity(n, 1);
  if (point === 'ninf' || point === '-inf') return limitAtInfinity(n, -1);
  if (point === 'zero' || point === '0') return limitAtZero(n);
  return { type: 'foul', reason: '不明な極限です' };
}

// limsup / liminf （x → +∞）
export function estimateLimsupInf(n, point) {
  if (isConstFunc(n)) {
    const v = evalN(n, 1);
    return Number.isFinite(v) ? { sup: v, inf: v } : { type: 'foul', reason: '定義できません' };
  }
  const ranges = [[50, 500, 0.37], [500, 5000, 3.7], [5000, 50000, 37]];
  let sup = -Infinity, inf = Infinity;
  const perRange = [];
  for (const [a, b, step] of ranges) {
    let rmax = -Infinity, rmin = Infinity;
    let sawNaN = false;
    for (let x = a; x <= b; x += step) {
      const v = evalN(n, x);
      if (Number.isNaN(v) || v === undefined) { sawNaN = true; break; }
      if (v === Infinity) { rmax = Infinity; continue; }
      if (v === -Infinity) { rmin = -Infinity; continue; }
      if (v > rmax) rmax = v;
      if (v < rmin) rmin = v;
    }
    if (sawNaN) return { type: 'foul', reason: '定義域外の値に近づく極限です' };
    perRange.push([rmax, rmin]);
    if (rmax > sup) sup = rmax;
    if (rmin < inf) inf = rmin;
  }
  // 収束するなら limsup = liminf = その極限
  const lim = limitAtInfinity(n, 1);
  if (lim.type === 'finite') return { sup: lim.value, inf: lim.value };
  if (lim.type === 'foul') {
    // 振動する有界関数（sin など）は上限・下限が存在
  }
  // 発散判定: 後の範囲で上限・下限がさらに伸び続ける
  const growthUp = perRange[2][0] > perRange[1][0] * 1.15 + 0.5 || perRange[2][0] > 1e4;
  const growthDown = perRange[2][1] < perRange[1][1] * 1.15 - 0.5 || perRange[2][1] < -1e4;
  if (growthUp) { sup = Infinity; inf = Infinity; }
  if (growthDown) { inf = -Infinity; if (perRange[2][0] < -1e4 || perRange[2][0] < perRange[1][0] * 1.15 - 0.5) sup = -Infinity; }
  return { sup, inf };
}

// 極限を適用: {kind:'finite',node} | {kind:'diverge'} | {kind:'foul',reason}
export function applyLimit(n, limitKind) {
  if (limitKind === 'limsup' || limitKind === 'liminf') {
    const r = estimateLimsupInf(n, 'pinf');
    if (r.type === 'foul') return { kind: 'foul', reason: r.reason };
    const v = limitKind === 'limsup' ? r.sup : r.inf;
    if (!Number.isFinite(v)) return { kind: 'diverge' };
    return { kind: 'finite', node: C(roundNice(v)) };
  }
  const r = estimateLimit(n, limitKind);
  if (r.type === 'foul') return { kind: 'foul', reason: r.reason };
  if (r.type === 'diverge') return { kind: 'diverge' };
  return { kind: 'finite', node: C(roundNice(r.value)) };
}

function roundNice(v) {
  if (Math.abs(v) < 1e-6) return 0;
  const ri = Math.round(v);
  if (Math.abs(v - ri) < 1e-4) return ri;
  for (let q = 2; q <= 12; q++) {
    const p = Math.round(v * q);
    if (Math.abs(v - p / q) < 1e-4) return p / q;
  }
  return Math.round(v * 10000) / 10000;
}

// 逆関数を構築（単純形は正確に、それ以外は inv ノード）
export function makeInverse(n) {
  const chk = inverseFoul(n);
  if (chk.foul) return { kind: 'foul', reason: chk.reason };
  // 単純形
  if (key(n) === 'x') return { kind: 'ok', node: X() };
  if (n.t === 'exp' && key(n.a) === 'x') return { kind: 'ok', node: logN(X()) };
  if (n.t === 'exp') {
    const k = linCoeff(n.a);
    if (k !== null) return { kind: 'ok', node: div(logN(X()), C(k)) };
  }
  const k = linCoeff(n);
  if (k !== null && k !== 0) return { kind: 'ok', node: div(X(), C(k)) };
  // 1/x
  if (n.t === 'div' && n.a.t === 'c' && n.a.v === 1 && key(n.b) === 'x') return { kind: 'ok', node: div(C(1), X()) };
  // 線形 ax+b
  if (n.t === 'add') {
    // a = k*x + b ?
    const ka = linCoeff(n.a);
    if (ka !== null && n.b.t === 'c') return { kind: 'ok', node: div(sub(X(), n.b), C(ka)) };
    const kb = linCoeff(n.b);
    if (kb !== null && n.a.t === 'c') return { kind: 'ok', node: div(sub(X(), n.a), C(kb)) };
  }
  return { kind: 'ok', node: invN(n) };
}

// 関数カードから AST を作る
export function funcCardToNode(typeId) {
  switch (typeId) {
    case 'f1': return C(1);
    case 'f0': return C(0);
    case 'fx': return X();
    case 'fx2': return pow(X(), C(2));
    case 'fex': return expN(X());
    case 'fsin': return sinN(X());
    case 'fcos': return cosN(X());
    default: return C(1);
  }
}
