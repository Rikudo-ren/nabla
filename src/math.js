// math.js — ナブラ演算子ゲーム 数学エンジン
// AST ベースの記号計算: 微分・積分・極限・線形従属判定

// ---------- AST 構築 ----------
export const C = (v) => ({ t: 'c', v: Number.isFinite(v) ? (Math.abs(v) < 1e-12 ? 0 : v) : (v > 0 ? 1e9 : -1e9) });
export const X = () => ({ t: 'x' });
export const add = (a, b) => simp({ t: 'add', a, b });
export const sub = (a, b) => simp({ t: 'add', a, b: neg(b) });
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

// ---------- 数値ヘルパー ----------
function gcd(a, b) { a = Math.abs(a); b = Math.abs(b); return b === 0 ? a : gcd(b, a % b); }
function rat(x) {
  if (!Number.isFinite(x)) return null;
  if (Number.isInteger(x)) return { n: x, d: 1 };
  for (let d = 2; d <= 200; d++) {
    const n = Math.round(x * d);
    if (Math.abs(x - n / d) < 1e-9 * Math.max(1, Math.abs(x))) {
      const g = gcd(n, d) || 1;
      return { n: n / g, d: d / g };
    }
  }
  return null;
}
const isNum = (x) => !!x && x.t === 'c';
const isOne = (x) => isNum(x) && x.v === 1;
const isZero = (x) => isNum(x) && x.v === 0;
const round15 = (v) => (Math.abs(v) < 1e-12 ? 0 : Math.round(v * 1e12) / 1e12);
function addRat(x, y) {
  const rx = rat(x), ry = rat(y);
  if (rx && ry) {
    const l = rx.d * ry.d / (gcd(rx.d, ry.d) || 1);
    return (rx.n * (l / rx.d) + ry.n * (l / ry.d)) / l;
  }
  return round15(x + y);
}

// ---------- 簡約 ----------
// どの経路で作られた関数も「これ以上きれいにならない形」に正規化する。
//  - 数値はまとめて約分（1/2 + 1/2 → 1）
//  - 積は因数ごとに指数をまとめる（x·x² → x³, eˣ·e⁻ˣ → 1）
//  - 商は負の指数として扱い約分（x²/x → x, 2x/4x² → 1/(2x)）
//  - 和は同類項をまとめる（2x+3x → 5x, (x+1)+(x+2) → 2x+3）
//  - 三角・指数・対数・平方根の基本変形、多項式の割り算
export function simp(n) { return simpNode(n); }

function simpNode(n) {
  if (!n) return n;
  switch (n.t) {
    case 'c': case 'x': return n;
    case 'neg': {
      const a = simpNode(n.a);
      if (isNum(a)) return C(round15(-a.v));
      if (a.t === 'neg') return a.a;
      if (a.t === 'mul') {
        const r = splitCoeff(a);
        if (r.k !== 1) return simpMul(C(round15(-r.k)), r.rest);
      }
      return { t: 'neg', a };
    }
    case 'add': return simpAdd(simpNode(n.a), simpNode(n.b));
    case 'mul': return simpMul(simpNode(n.a), simpNode(n.b));
    case 'div': return simpDiv(simpNode(n.a), simpNode(n.b));
    case 'pow': return simpPow(simpNode(n.a), simpNode(n.b));
    case 'exp': return simpExp(simpNode(n.a));
    case 'sin': return simpTrig('sin', simpNode(n.a));
    case 'cos': return simpTrig('cos', simpNode(n.a));
    case 'log': return simpLog(simpNode(n.a));
    case 'sqrt': return simpSqrt(simpNode(n.a));
    case 'abs': return simpAbs(simpNode(n.a));
    case 'inv': {
      // 逆関数が初等関数で書けるなら展開する（(x³)⁻¹ のような表示を残さない）
      const inner = simpNode(n.f);
      if (!containsInv(inner)) {
        const r = makeInverse(inner);
        if (r.kind === 'ok') return r.node;
      }
      return { t: 'inv', f: inner };
    }
    default: return n;
  }
}

function nToNeg(x) {
  if (isNum(x)) return C(round15(-x.v));
  if (x.t === 'neg') return x.a;
  return { t: 'neg', a: x };
}

/* ---------- 和 ---------- */
function collectTerms(n, out) {
  if (n.t === 'add') { collectTerms(n.a, out); collectTerms(n.b, out); }
  else out.push(n);
}

function simpAdd(a, b) {
  if (isZero(a)) return b;
  if (isZero(b)) return a;
  if (a.t === 'neg' && a.a.t === 'add') return simpAdd(simpAdd(nToNeg(a.a.a), nToNeg(a.a.b)), b);
  if (b.t === 'neg' && b.a.t === 'add') return simpAdd(a, simpAdd(nToNeg(b.a.a), nToNeg(b.a.b)));
  const raw = [];
  collectTerms(a, raw);
  collectTerms(b, raw);

  const items = [];
  for (const term of raw) {
    if (isZero(term)) continue;
    // 引き算（-g）は係数 -1 の項として集める
    if (term.t === 'neg') {
      const d = decomposeTerm(term.a);
      items.push({ ...d, k: -d.k });
      continue;
    }
    items.push(decomposeTerm(term));
  }
  const merged = normSumItems(items);
  if (!merged.length) return C(0);
  const nodes = merged.map((g) => ({ k: g.k, node: factorNode(g.base, C(g.exp)) }));
  if (nodes.length === 1) return scaled(nodes[0].node, nodes[0].k);
  nodes.sort((x, y) => cmpCompound(x.node, y.node, x.k, y.k));

  let out = scaled(nodes[0].node, nodes[0].k);
  for (let i = 1; i < nodes.length; i++) {
    const nn = scaled(nodes[i].node, nodes[i].k);
    out = { t: 'add', a: out, b: nn };
  }
  return normalizeSumDisplay(out);
}

// 先頭が負で定数項が正のときは定数項を先頭に置く（-x+1 → 1-x）
function normalizeSumDisplay(n) {
  if (!n || n.t !== 'add') return n;
  const terms = asTermList(n);
  const leadNeg = isNegativeTerm(terms[0]);
  const lastConstPos = (() => {
    const t = terms[terms.length - 1];
    return t.t === 'c' && t.v > 0;
  })();
  if (!leadNeg || !lastConstPos) return n;
  const reordered = [terms[terms.length - 1], ...terms.slice(0, -1)];
  let out = reordered[0];
  for (let i = 1; i < reordered.length; i++) out = { t: 'add', a: out, b: reordered[i] };
  return out;
}
function isNegativeTerm(t) {
  if (!t) return false;
  if (t.t === 'neg') return true;
  if (t.t === 'c') return t.v < 0;
  if (t.t === 'mul') {
    const fs = asFactorList(t);
    return fs.some((f) => f.t === 'c' && f.v < 0);
  }
  return false;
}

// k·node（k は有理数）
function scaled(node, k) {
  if (Math.abs(k - 1) < 1e-12) return node;
  if (Math.abs(k + 1) < 1e-12) return nToNeg(node);
  if (isNum(node)) return C(round15(k * node.v));
  return scaledRaw(node, k);
}
function mulNum(coef, node) {
  if (isNum(node)) return C(round15(coef.v * node.v));
  if (isOne(node)) return coef;
  // 係数が分数なら「分子×node / 分母」の形にして約分を効かせる
  const r = rat(coef.v);
  if (r && r.d !== 1) {
    const inner = r.n === 1 ? node : { t: 'mul', a: C(r.n), b: node };
    const d = splitCoeff(inner);
    const g = gcd(Math.abs(d.k * r.d) || 1, 1);
    return { t: 'div', a: r.n === 1 ? node : mulRaw(C(r.n), node), b: C(r.d) };
  }
  return { t: 'mul', a: coef, b: node };
}

function cmpSumItem(a, b) {
  const da = xDegreeOf(a), db = xDegreeOf(b);
  if (da !== db) return db - da; // 次数の高い順
  return compareNode(a, b);
}
// 複合項（x²eˣ など）は「x の次数 → 因数の種類」で並べる
function cmpCompound(a, b, ka, kb) {
  const da = xDegreeOf(a), db = xDegreeOf(b);
  if (da !== db) return db - da;             // x の次数の高い順
  // 同次数: 正の項を先に、そのあと因数の種類順
  const sa = (ka !== undefined && ka < 0) ? 1 : 0;
  const sb = (kb !== undefined && kb < 0) ? 1 : 0;
  if (sa !== sb) return sa - sb;
  const k1 = key(a), k2 = key(b);
  return k1 < k2 ? -1 : k1 > k2 ? 1 : 0;
}
// 項に含まれる x の次数（eˣ など x 以外は 0 次として数える。並べ替え専用）
function xDegreeOf(node) {
  if (isNum(node)) return 0;
  if (node.t === 'x') return 1;
  if (node.t === 'pow' && key(node.a) === 'x' && isNum(node.b)) return node.b.v;
  if (node.t === 'mul') return xDegreeOf(node.a) + xDegreeOf(node.b);
  if (node.t === 'div') return xDegreeOf(node.a) - xDegreeOf(node.b);
  if (node.t === 'neg') return xDegreeOf(node.a);
  return 0;
}

/* ---------- 項の分解 ---------- */
function decomposeTerm(term) {
  const r = splitCoeff(term);
  const p = asPowN(r.rest);
  if (p && isNum(p.exp)) return { k: r.k, base: p.base, exp: p.exp.v, baseKey: `${key(p.base)}^${p.exp.v}` };
  if (isNum(r.rest)) return { k: r.k * r.rest.v, base: C(1), exp: 0, baseKey: 'one' };
  return { k: r.k, base: r.rest, exp: 1, baseKey: `${key(r.rest)}^1` };
}

/* ---------- 係数の抽出 ---------- */
function splitCoeff(x) {
  if (isNum(x)) return { k: x.v, rest: C(1) };
  if (x.t === 'neg') { const r = splitCoeff(x.a); return { k: -r.k, rest: r.rest }; }
  if (x.t === 'div') {
    // (a·g)/(c·g) 形式: 係数だけを取り出して約分する
    const rn = splitCoeff(x.a), rd = splitCoeff(x.b);
    if (rd.rest && isNum(rd.rest)) {
      return { k: (rn.k) / (rd.k * rd.rest.v), rest: rn.rest };
    }
    if (isOne(rd.rest)) return { k: rn.k / rd.k, rest: rn.rest };
  }
  if (x.t === 'mul') {
    if (isNum(x.a)) return { k: x.a.v, rest: x.b };
    if (isNum(x.b)) return { k: x.b.v, rest: x.a };
    const ra = splitCoeff(x.a);
    if (ra.k !== 1) return { k: ra.k, rest: simpMul(ra.rest, x.b) };
    const rb = splitCoeff(x.b);
    if (rb.k !== 1) return { k: rb.k, rest: simpMul(x.a, rb.rest) };
  }
  return { k: 1, rest: x };
}

/* ---------- 積・商（共通の因数エンジン） ---------- */
// 指数つき因数（指数は AST ノード）
function asPowN(n) {
  if (n.t === 'x') return { base: X(), exp: C(1) };
  if (n.t === 'pow') return { base: n.a, exp: n.b };
  if (n.t === 'sqrt') return { base: n.a, exp: C(0.5) };
  return null;
}
// 指数つき因数（指数は数値。数値でない指数は null）
function asPow(n) {
  const p = asPowN(n);
  if (!p || !isNum(p.exp)) return null;
  return { base: p.base, exp: p.exp.v };
}
// 線形係数 k（k·x の形のとき）
export function linCoeff(n) {
  if (n.t === 'x') return 1;
  if (n.t === 'neg') { const k = linCoeff(n.a); return k === null ? null : -k; }
  if (n.t === 'mul') {
    if (isNum(n.a) && n.b.t === 'x') return n.a.v;
    if (isNum(n.b) && n.a.t === 'x') return n.b.v;
    if (isNum(n.a)) { const k = linCoeff(n.b); return k === null ? null : n.a.v * k; }
    if (isNum(n.b)) { const k = linCoeff(n.a); return k === null ? null : n.b.v * k; }
  }
  if (n.t === 'div' && isNum(n.b) && n.b.v !== 0) { const k = linCoeff(n.a); return k === null ? null : k / n.b.v; }
  return null;
}

const copyNode = (n) => JSON.parse(JSON.stringify(n));

function factorize(n, sign, acc) {
  if (n.t === 'exp') {
    const kk = 'exp-base';
    const cur = acc.map.get(kk);
    const e = sign > 0 ? n.a : nToNeg(n.a);
    acc.map.set(kk, { base: { t: 'exp', a: X() }, exp: cur ? simpAdd(cur.exp, e) : e, isExp: true });
    return;
  }
  if (isNum(n)) {
    if (sign > 0) acc.k *= n.v;
    else acc.k = n.v === 0 ? acc.k : acc.k / n.v;
    return;
  }
  if (n.t === 'neg') { acc.k *= -1; factorize(n.a, sign, acc); return; }
  if (n.t === 'mul') { factorize(n.a, sign, acc); factorize(n.b, sign, acc); return; }
  if (n.t === 'div') { factorize(n.a, sign, acc); factorize(n.b, -sign, acc); return; }
  const p = asPowN(n);
  const base = p ? p.base : n;
  const exp = p ? p.exp : C(1);
  const kk = key(base);
  const e = sign > 0 ? exp : nToNeg(exp);
  const cur = acc.map.get(kk);
  acc.map.set(kk, { base, exp: cur ? simpAdd(cur.exp, e) : e });
}

function rebuildProduct(acc) {
  const numFactors = [], denFactors = [];
  let k = acc.k;
  if (!Number.isFinite(k)) k = 0;

  for (const it of acc.map.values()) {
    const e = it.exp;
    if (it.isExp) {
      numFactors.push(simpExp(e));
      continue;
    }
    if (isNum(e)) {
      const v = round15(e.v);
      if (Math.abs(v) < 1e-12) continue;
      if (Number.isInteger(v) && v > 0) numFactors.push(factorNode(it.base, C(v)));
      else if (Number.isInteger(v)) denFactors.push(factorNode(it.base, C(-v)));
      else numFactors.push(factorNode(it.base, C(v)));
    } else {
      numFactors.push({ t: 'pow', a: it.base, b: e });
    }
  }

  // 数値係数（分子・分母に分けて約分）
  let kn = k, kd = 1;
  const rk = rat(k);
  if (rk) { kn = rk.n; kd = rk.d; }

  const sortAsc = (arr) => arr.sort(compareNode);
  sortAsc(numFactors); sortAsc(denFactors);

  // 分母の先頭に数値係数があれば分子側の数値とまとめて約分
  if (denFactors.length && isNum(denFactors[0])) {
    kd *= denFactors[0].v;
    denFactors.shift();
  }
  const g = gcd(Math.abs(kn), Math.abs(kd)) || 1;
  kn /= g; kd /= g;

  const prodOf = (arr) => {
    let out = null;
    for (const f of arr) out = out === null ? f : mulRaw(out, f);
    return out;
  };
  let N = prodOf(numFactors);
  let D = prodOf(denFactors);

  if (N === null) N = C(1);
  if (isNum(N) && D === null) return C(round15(N.v * (kn / kd)));
  if (Number.isInteger(kn) && kn !== 1) N = isNum(N) ? C(round15(N.v * kn)) : mulRaw(C(kn), N);
  else if (!Number.isInteger(kn)) {
    const rr = rat(kn / kd);
    N = mulRaw(C(kn), N);
    kd = kd; // 分数係数は下で処理
  }
  let denOut = D;
  if (kd !== 1) denOut = denOut ? mulRaw(C(kd), denOut) : C(kd);
  if (!denOut) return N;
  return flatDiv(N, denOut);
}

function factorNode(base, exp) {
  if (isNum(exp)) {
    const e = exp.v;
    if (e === 0) return C(1);
    if (e === 1) return base;
    if (e === 0.5) return sqrtRaw(base);
    if (e === -0.5) return divRaw(C(1), sqrtRaw(base));
    if (e === -1) return divRaw(C(1), base);
    if (Number.isInteger(e) && e < 0) return divRaw(C(1), powRaw(base, C(-e)));
    return powRaw(base, C(round15(e)));
  }
  return powRaw(base, exp);
}
const mulRaw = (a, b) => ({ t: 'mul', a, b });
const divRaw = (a, b) => ({ t: 'div', a, b });
const powRaw = (a, b) => ({ t: 'pow', a, b });
const sqrtRaw = (a) => (isNum(a) ? simpSqrt(a) : { t: 'sqrt', a });

function simpMul(a, b) {
  if (isZero(a) || isZero(b)) return C(0);
  if (isNum(a) && isNum(b)) return C(round15(a.v * b.v));
  // 数値係数は和に分配する（-2(x+e^x) → -2x-2e^x）
  if (isNum(a) && b.t === 'add') return simpAdd(simpMul(a, b.a), simpMul(a, b.b));
  if (isNum(b) && a.t === 'add') return simpAdd(simpMul(a.a, b), simpMul(b, a.b));
  const acc = { k: 1, map: new Map() };
  factorize(a, 1, acc);
  factorize(b, 1, acc);
  return rebuildProduct(acc);
}

function simpDiv(a, b) {
  if (isZero(b)) return divRaw(a, b);
  if (isZero(a)) return C(0);
  if (isOne(b)) return a;
  if (isNum(a) && isNum(b)) return C(round15(a.v / b.v));
  if (key(a) === key(b)) return C(1);
  // 入れ子の分数を平坦化
  if (a.t === 'div') return simpDiv(a.a, simpMul(a.b, b));
  if (b.t === 'div') return simpDiv(simpMul(a, b.b), b.a);
  // 多項式どうしなら割り算（(x²-1)/(x-1) → x+1）
  const exact = polyDivide(a, b);
  if (exact) return simpNode(exact);
  const acc = { k: 1, map: new Map() };
  factorize(a, 1, acc);
  factorize(b, -1, acc);
  return rebuildProduct(acc);
}

/* ---------- 多項式の割り算（x について） ---------- */
function toPoly(n) {
  switch (n.t) {
    case 'c': return [n.v];
    case 'x': return [0, 1];
    case 'neg': { const p = toPoly(n.a); return p && p.map((v) => -v); }
    case 'add': {
      const p = toPoly(n.a), q = toPoly(n.b);
      if (!p || !q) return null;
      return polyAdd(p, q);
    }
    case 'mul': {
      const p = toPoly(n.a), q = toPoly(n.b);
      if (!p || !q) return null;
      return polyMul(p, q);
    }
    case 'div': {
      const p = toPoly(n.a), q = toPoly(n.b);
      if (!p || !q || q.length !== 1 || q[0] === 0) return null;
      return p.map((v) => v / q[0]);
    }
    case 'pow': {
      if (key(n.a) !== 'x' || !isNum(n.b) || !Number.isInteger(n.b.v) || n.b.v < 0 || n.b.v > 12) return null;
      const p = new Array(n.b.v + 1).fill(0);
      p[n.b.v] = 1;
      return p;
    }
    default: return null;
  }
}
function polyAdd(p, q) {
  const out = new Array(Math.max(p.length, q.length)).fill(0);
  for (let i = 0; i < p.length; i++) out[i] += p[i];
  for (let i = 0; i < q.length; i++) out[i] += q[i];
  return polyTrim(out);
}
function polyMul(p, q) {
  const out = new Array(p.length + q.length - 1).fill(0);
  for (let i = 0; i < p.length; i++) for (let j = 0; j < q.length; j++) out[i + j] += p[i] * q[j];
  return polyTrim(out);
}
function polyTrim(p) {
  const out = [...p];
  while (out.length > 1 && Math.abs(out[out.length - 1]) < 1e-12) out.pop();
  return out;
}
function polyDeg(p) { return polyTrim(p).length - 1; }
// 多項式の係数を整数にスケールする（約分で係数が変わらないように）
function polyScaleToInt(p) {
  let k = 1;
  for (const v of p) {
    if (Math.abs(v) < 1e-12) continue;
    const r = rat(v);
    if (!r) return { poly: p, k: 1 };
    k = lcmInt(k, r.d);
  }
  let out = p.map((v) => Math.round(v * k * 1e9) / 1e9);
  const g = polyGcdInt(out);
  if (g > 1) { out = out.map((v) => v / g); k = k / g; }
  return { poly: out, k };
}
function lcmInt(a, b) { return (a * b) / gcd(a, b); }
function polyGcdInt(p) {
  let g = 0;
  for (const v of p) {
    if (Math.abs(v) < 1e-12) continue;
    const iv = Math.round(v * 1000);
    g = gcd(g || Math.abs(iv), Math.abs(iv));
  }
  return g / 1000 || 1;
}
function polySubtractScaled(rem, factor, degShift) {
  for (let i = 0; i < factor.length; i++) rem[i + degShift] -= factor[i];
}
function polyDivide(numNode, denNode) {
  const N0 = toPoly(numNode), D0 = toPoly(denNode);
  if (!N0 || !D0) return null;
  const sc = polyScaleToInt(N0), sd = polyScaleToInt(D0);
  let N = sc.poly, D = sd.poly;
  const dn = polyDeg(D);
  if (dn < 1) return null;          // 分母が定数 → 指数エンジンに任せる
  if (polyDeg(N) < dn) return null; // 割れない
  const lead = D[dn];
  let rem = [...N];
  const quot = new Array(Math.max(1, polyDeg(N) - dn + 1)).fill(0);
  for (let d = polyDeg(rem); d >= dn; d = polyDeg(rem)) {
    const c = rem[d] / lead;
    if (Math.abs(c) < 1e-12) break;
    quot[d - dn] += c;
    for (let i = 0; i <= dn; i++) rem[d - dn + i] -= c * D[i];
    rem = polyTrim(rem);
    if (rem.length === 1 && Math.abs(rem[0]) < 1e-9) { rem = [0]; break; }
  }
  if (Math.abs(rem[0]) > 1e-9 || polyDeg(rem) > 0) return null; // 割り切れない
  // N/D = (N_int/kN)/(D_int/kD) = (kD/kN)·quot
  return polyToNode(polyTrim(quot).map((v) => v * (sd.k / sc.k)));
}
// 多項式の係数をそのまま積む（simpDiv を再帰的に呼ばない）
function scaledRaw(node, k) {
  if (Math.abs(k - 1) < 1e-12) return node;
  if (Math.abs(k + 1) < 1e-12) return nToNeg(node);
  if (isNum(node)) return C(round15(k * node.v));
  const r = rat(k);
  if (r && r.d !== 1) {
    // 分母の係数と約分（2x/4 → x/2）
    const inner = r.n === 1 ? node : mulRaw(C(r.n), node);
    const s = splitCoeff(inner);
    const kk = s.k / r.d;
    const kr = rat(kk);
    if (kr && kr.d === 1) return scaledRaw(s.rest, kr.n);
    return divRaw(mulRaw(C(kr ? kr.n : kk), s.rest), C(kr ? kr.d : 1));
  }
  return mulRaw(C(round15(k)), node);
}

function polyToNode(p) {
  const terms = [];
  for (let d = p.length - 1; d >= 0; d--) {
    const coef = p[d];
    if (Math.abs(coef) < 1e-12) continue;
    const node = d === 0 ? C(1) : factorNode(X(), C(d));
    terms.push(scaledRaw(node, coef));
  }
  if (!terms.length) return C(0);
  return mkAddChain(terms);
}
function mkAddChain(terms) {
  let out = terms[0];
  for (let i = 1; i < terms.length; i++) out = { t: 'add', a: out, b: terms[i] };
  return out;
}

// 和を式の形に戻す（負の項は引き算として表す）
function addNode(a, b) {
  if (b.t === 'neg') return { t: 'add', a, b: { t: 'neg', a: b.a } };
  return { t: 'add', a, b };
}
// 平坦化した項リストから和を構築し、マイナスの項を後ろへ
function buildSum(terms) {
  if (!terms.length) return C(0);
  if (terms.length === 1) return terms[0];
  return mkAddChain(terms);
}
// 和の正規化（同類項まとめ・順序付け）を項リストで行う
function normSumItems(items) {
  const constItems = items.filter((it) => it.exp === 0);
  let constSum = 0;
  for (const it of constItems) constSum = addRat(constSum, it.k);
  const groups = new Map();
  for (const it of items) {
    if (it.exp === 0) continue;
    const g = groups.get(it.baseKey);
    if (g) g.k = addRat(g.k, it.k);
    else groups.set(it.baseKey, { ...it });
  }
  const out = [];
  for (const g of groups.values()) {
    if (Math.abs(g.k) < 1e-12) continue;
    out.push(g);
  }
  if (Math.abs(constSum) > 1e-12) out.push({ k: constSum, base: C(1), exp: 0, baseKey: 'one' });
  return out;
}

// 分子・分母を平坦化して 1 本の分数にする
function flatDiv(N, D) {
  const numF = [], denF = [];
  let k = 1;
  const walk = (n, invert) => {
    if (!n) return;
    if (isNum(n)) { k = invert ? (n.v === 0 ? k : k / n.v) : k * n.v; return; }
    if (n.t === 'div') { walk(n.a, invert); walk(n.b, !invert); return; }
    if (n.t === 'mul') { walk(n.a, invert); walk(n.b, invert); return; }
    if (n.t === 'neg') { k *= -1; walk(n.a, invert); return; }
    (invert ? denF : numF).push(n);
  };
  walk(N, false);
  walk(D, true);
  const prodOf = (arr) => {
    arr.sort(compareNode);
    let out = null;
    for (const f of arr) out = out === null ? f : mulRaw(out, f);
    return out;
  };
  let num = prodOf(numF);
  let den = prodOf(denF);
  const rk = rat(k);
  if (rk) { 
    if (rk.n !== 1) num = num ? mulRaw(C(rk.n), num) : C(rk.n);
    if (rk.d !== 1) den = den ? mulRaw(C(rk.d), den) : C(rk.d);
  } else if (k !== 1) {
    num = num ? mulRaw(C(round15(k)), num) : C(round15(k));
  }
  if (!num) num = C(1);
  if (isNum(num) && isNum(den)) return C(round15(num.v / den.v));
  // 分子の符号は分数の外へ
  if (isNum(num) && num.v < 0) return nToNeg(flatDiv(C(-num.v), den));
  if (num.t === 'mul' && isNum(num.a) && num.a.v < 0) return nToNeg(flatDiv(mulRaw(C(-num.a.v), num.b), den));
  if (den && isNum(den) && den.v === 1) return num;
  if (den && isNum(den) && den.v === -1) return nToNeg(num);
  if (!den) return num;
  if (key(num) === key(den)) return C(1);
  return divRaw(num, den);
}

/* ---------- 冪 ---------- */
function simpPow(base, exp) {
  if (isNum(exp)) {
    const e = exp.v;
    if (e === 0) return C(1);
    if (e === 1) return base;
    if (isNum(base)) {
      const v = Math.pow(base.v, e);
      if (Number.isFinite(v)) return C(round15(v));
    }
    if (base.t === 'pow') return simpPow(base.a, simpMul(base.b, exp));
    if (base.t === 'sqrt') return simpPow(base.a, C(round15(e / 2)));
    if (base.t === 'mul') {
      const r = splitCoeff(base);
      if (r.k !== 1) return simpMul(simpPow(C(r.k), exp), simpPow(r.rest, exp));
      return simpMul(simpPow(base.a, exp), simpPow(base.b, exp));
    }
    if (base.t === 'exp') return simpExp(simpMul(base.a, exp));
    if (e === 0.5) return simpSqrt(base);
    if (e === -0.5) return simpDiv(C(1), simpSqrt(base));
    if (e === -1) return simpDiv(C(1), base);
    if (Number.isInteger(e) && e < 0) return simpDiv(C(1), simpPow(base, C(-e)));
  }
  if (isOne(base)) return C(1);
  if (isZero(base) && isNum(exp) && exp.v > 0) return C(0);
  if (base.t === 'exp') return simpExp(simpMul(base.a, exp));
  return { t: 'pow', a: base, b: exp };
}

/* ---------- 指数・対数・三角・平方根 ---------- */
function simpExp(a) {
  if (isZero(a)) return C(1);
  if (isNum(a)) { const v = Math.exp(a.v); if (Number.isFinite(v)) return C(round15(v)); }
  if (a.t === 'log') return simpNode(a.a);
  if (a.t === 'neg') return { t: 'exp', a };
  // e^{x·log b} = b^x（底の変換）
  const factors = asFactorList(a);
  if (factors.length > 1) {
    const i = factors.findIndex((f) => f.t === 'log' && isNum(f.a) && f.a.v > 0 && Math.abs(f.a.v - 1) > 1e-12);
    if (i >= 0) {
      const rest = factors.filter((_, j) => j !== i);
      let deg = rest[0];
      for (let j = 1; j < rest.length; j++) deg = simpMul(deg, rest[j]);
      return simpPow(C(round15(factors[i].a.v)), simpNode(deg));
    }
  }
  return { t: 'exp', a };
}
function simpLog(a) {
  if (isOne(a)) return C(0);
  if (isNum(a)) {
    const v = Math.log(a.v);
    if (!Number.isFinite(v)) return { t: 'log', a };
    // 整数・簡単な分数になる場合のみ数値化（log 2 などは記号のまま残す）
    const nice = roundNice(v);
    if (Math.abs(v - nice) < 1e-9) return C(round15(v));
    return { t: 'log', a };
  }
  if (a.t === 'exp') return simpNode(a.a);
  if (a.t === 'pow' && isNum(a.b) && isNum(a.a) && a.a.v > 0) return simpMul(a.b, simpLog(a.a));
  if (a.t === 'mul') {
    const r = splitCoeff(a);
    if (r.k > 0 && r.k !== 1) return simpAdd(C(round15(Math.log(r.k))), simpLog(r.rest));
  }
  if (a.t === 'exp') return simpNode(a.a);
  if (a.t === 'pow' && isNum(a.b) && isNum(a.a) && a.a.v > 0) return simpMul(a.b, simpLog(a.a));
  if (a.t === 'mul') {
    const r = splitCoeff(a);
    if (r.k > 0 && r.k !== 1) return simpAdd(C(round15(Math.log(r.k))), simpLog(r.rest));
  }
  return { t: 'log', a };
}
function simpTrig(kind, a) {
  if (isNum(a)) {
    const v = kind === 'sin' ? Math.sin(a.v) : Math.cos(a.v);
    if (Math.abs(v) < 1e-12) return C(0);
    if (Math.abs(Math.abs(v) - 1) < 1e-12) return C(Math.sign(v));
    return { t: kind, a };
  }
  if (a.t === 'neg') return kind === 'sin' ? nToNeg(simpTrig('sin', a.a)) : simpTrig('cos', a.a);
  if (kind === 'sin' && a.t === 'sin') return { t: 'sin', a };
  return { t: kind, a };
}
function simpSqrt(a) {
  if (isNum(a)) {
    if (a.v < 0) return { t: 'sqrt', a };
    const v = Math.sqrt(a.v);
    if (Number.isInteger(v)) return C(v);
    return { t: 'sqrt', a };
  }
  if (a.t === 'pow' && isNum(a.b)) {
    if (a.b.v === 2) return simpAbs(copyNode(a.a));
    if (Math.abs(a.b.v) < 1e-12) return C(1);
  }
  if (a.t === 'mul') {
    const r = splitCoeff(a);
    if (r.k !== 1) {
      const sq = Math.sqrt(Math.abs(r.k));
      if (Number.isInteger(sq)) return simpMul(C(sq), simpSqrt(r.rest));
    }
  }
  return { t: 'sqrt', a };
}
function simpAbs(a) {
  if (isNum(a)) return C(Math.abs(a.v));
  if (a.t === 'abs') return a;
  if (a.t === 'neg') return simpAbs(a.a);
  if (a.t === 'mul') {
    const r = splitCoeff(a);
    if (r.k !== 1 && Math.abs(r.k) !== 1) {
      return simpMul(C(Math.abs(r.k)), simpAbs(r.rest));
    }
  }
  return { t: 'abs', a };
}

/* ---------- 表示順序 ---------- */
function nodeRank(n) {
  switch (n.t) {
    case 'c': return 0;
    case 'x': return 1;
    case 'pow': return 2;
    case 'exp': return 3;
    case 'sin': case 'cos': return 4;
    case 'log': case 'sqrt': case 'abs': return 5;
    case 'div': return 6;
    case 'mul': return 7;
    case 'add': return 8;
    case 'neg': return 9;
    case 'inv': return 10;
    default: return 11;
  }
}
function compareNode(a, b) {
  const ra = nodeRank(a), rb = nodeRank(b);
  if (ra !== rb) return ra - rb;
  const ka = key(a), kb = key(b);
  return ka < kb ? -1 : ka > kb ? 1 : 0;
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
      case 'pow': {
        const b = evalN(n.a, x), e = evalN(n.b, x);
        if (b < 0 && Number.isFinite(e) && Math.abs(e) < 1) {
          // 有理数指数 1/q（q 奇数）は実数の奇数乗根として評価する
          const r = rat(e);
          if (r && r.n === 1 && r.d % 2 === 1) return -Math.pow(-b, e);
          if (r && r.n === -1 && r.d % 2 === 1) return -Math.pow(-b, e);
        }
        return Math.pow(b, e);
      }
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
    // 不連続点の近傍（|f| が発散）は単調性の判定に使わない
    if (Math.abs(fp) > 1e4 || Math.abs(fm) > 1e4) continue;
    if (Math.abs(evalN(f, x)) > 1e4) continue;
    const d = (fp - fm) / (2 * h);
    if (d > 1e-9) pos++; else if (d < -1e-9) negS++;
  }
  if (pos > 0 && negS === 0) return 1;
  if (negS > 0 && pos === 0) return -1;
  return 0;
}

// ---------- LaTeX ----------
const asFactorList = (n) => (n.t === 'mul' ? [...asFactorList(n.a), ...asFactorList(n.b)] : [n]);
const asTermList = (n) => (n.t === 'add' ? [...asTermList(n.a), ...asTermList(n.b)] : [n]);

const rank = (f) => {
  if (f.t === 'c') return 0;
  if (f.t === 'x') return 1;
  if (f.t === 'pow' && f.a.t === 'x') return 1;
  if (f.t === 'exp' || (f.t === 'pow' && f.a.t === 'c')) return 3;
  if (f.t === 'sin' || f.t === 'cos') return 4;
  if (f.t === 'log' || f.t === 'sqrt') return 5;
  if (f.t === 'pow') return 6;
  if (f.t === 'inv') return 7;
  return 8;
};

function wrapIfSum(n, s) {
  return (n.t === 'add' || (n.t === 'neg' && n.a.t === 'add')) ? `\\left(${s}\\right)` : s;
}

function powLatex(n) {
  const base = toLatex(n.a);
  const exp = toLatex(n.b);
  const plain = n.a.t === 'x' || n.a.t === 'c';
  // 有理数指数は分数表示（x^{3/2} など）を整える
  if (n.b.t === 'c' && !Number.isInteger(n.b.v)) {
    const r = rat(n.b.v);
    if (r && r.d !== 1) {
      const sign = r.n < 0 ? -1 : 1;
      const e = Math.abs(r.n);
      let inner;
      if (e === 1) inner = r.d === 2 ? `\\sqrt{${base}}` : `\\sqrt[${r.d}]{${base}}`;
      else if (r.d === 2) inner = plain ? `${base}^{\\frac{${e}}{2}}` : `\\left(${base}\\right)^{\\frac{${e}}{2}}`;
      else inner = `\\left(\\sqrt[${r.d}]{${base}}\\right)^{${e}}`;
      return sign < 0 ? `\\frac{1}{${inner}}` : inner;
    }
  }
  if (n.b.t === 'c' && n.b.v === -1) return `\\frac{1}{${base}}`;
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
  // 分数因子・負の指数は分母にまとめる
  const fracs = [];
  const plainFactors = [];
  for (const f of rest) {
    if (f.t === 'div') fracs.push(f);
    else if (f.t === 'pow' && isNum(f.b) && f.b.v < 0) {
      const e = isNum(f.b) ? f.b.v : 0;
      const pos = { t: 'pow', a: f.a, b: C(Math.abs(e)) };
      fracs.push({ t: 'div', a: C(1), b: Math.abs(e) === 1 ? f.a : pos });
    } else plainFactors.push(f);
  }
  plainFactors.sort((a, b) => rank(a) - rank(b));

  let numer = [];
  let denom = [];
  for (const f of fracs) {
    for (const nf of asFactorList(f.a)) if (!isOne(nf)) numer.push(nf);
    for (const df of asFactorList(f.b)) if (!isOne(df)) denom.push(df);
  }
  const ac = Math.abs(coeff);
  const parts = [];
  if (ac !== 1 || (!plainFactors.length && !fracs.length)) parts.push(cLatex(ac));
  for (const f of plainFactors) parts.push(isCompound(f) ? `\\left(${toLatex(f)}\\right)` : toLatex(f));
  for (const nf of numer) parts.push(isCompound(nf) ? `\\left(${toLatex(nf)}\\right)` : toLatex(nf));

  let out = parts.join('\\,');
  if (denom.length) {
    const dParts = denom.map((d) => toLatex(d));
    const d = dParts.length === 1 ? dParts[0] : dParts.join('\\,');
    if (out === '') out = '1';
    return `\\frac{${coeff < 0 ? '-' : ''}${out}}{${d}}`;
  }
  return (coeff < 0 ? '-' : '') + out;
}
function cLatex(v) {
  if (Math.abs(v - Math.round(v)) < 1e-9) return `${Math.round(v)}`;
  const f = toFraction(v);
  return f || `${Math.round(v * 10000) / 10000}`;
}
// かっこが必要な因数か（和・差・負）
function isCompound(f) {
  return f.t === 'add' || f.t === 'neg' || (f.t === 'div' && f.a.t === 'add');
}

function addLatex(n) {
  const terms = asTermList(n);
  let out = '';
  terms.forEach((term, i) => {
    let sign = 1;
    let t = term;
    if (t.t === 'neg') { sign = -1; t = t.a; }
    if (t.t === 'c' && t.v < 0) { sign *= -1; t = C(-t.v); }
    if (t.t === 'mul') {
      const fs = asFactorList(t);
      if (fs[0].t === 'c' && fs[0].v < 0) {
        sign *= -1;
        t = simp({ t: 'mul', a: C(-fs[0].v), b: fs.slice(1).reduce((a, b) => ({ t: 'mul', a, b })) });
      }
    }
    let s = toLatex(t);
    if (t.t === 'add') s = `\\left(${s}\\right)`;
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
      const numNode = n.a;
      const num = isCompound(numNode) && numNode.t !== 'add' ? `\\left(${toLatex(numNode)}\\right)` : toLatex(numNode);
      const den = n.b.t === 'add' ? `\\left(${toLatex(n.b)}\\right)` : toLatex(n.b);
      return `\\frac{${num}}{${den}}`;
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
    case 'cos': return mul(nToNeg(sinN(n.a)), derivative(n.a));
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
      // (poly)/(x^n) は多項式の項ごとに積分する（再帰ループを避ける）
      const p = asPow(n.b);
      if (p && key(p.base) === 'x') {
        const terms = [];
        collectTerms(n.a, terms);
        let acc = null;
        for (const term of terms) {
          const r = splitCoeff(term);
          const tp = asPow(r.rest);
          if (!tp || key(tp.base) !== 'x') return null;
          const e = tp.exp - p.exp;
          let piece;
          if (Math.abs(e + 1) < 1e-12) piece = logN(absN(X()));
          else piece = div(pow(X(), C(round15(e + 1))), C(round15(e + 1)));
          const scaledPiece = mul(C(r.k), piece);
          acc = acc === null ? scaledPiece : add(acc, scaledPiece);
        }
        return acc;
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
function containsInv(n) {
  if (!n || typeof n !== 'object') return false;
  if (n.t === 'inv') return true;
  return Object.values(n).some((v) => v && typeof v === 'object' && containsInv(v));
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
  // 実数で定義できるのは「中身が負になる点がない」場合のみ。
  // 負になる点があっても、それが孤立点（例: (x+1)^2 の -1）なら許容する。
  let negative = 0, defined = 0;
  for (const x of SAMPLE_X) {
    const v = evalN(n, x);
    if (!Number.isFinite(v)) continue;
    defined++;
    if (v < -1e-9) negative++;
  }
  if (negative === 0) return { foul: false };
  // 負の領域が広い（サンプルの 2 割以上）なら反則
  if (defined > 0 && negative / defined < 0.08) return { foul: false };
  return { foul: true, reason: '平方根の中が負になる点があります（実数の範囲で定義できません）' };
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

// 逆関数を構築する。f(x)=y を初等関数の範囲で y について解く。
//   n … 元の式（変数 x） / 返り値は変数 y で書かれた逆関数
function solveFor(n, rhs) {
  if (key(n) === 'x') return rhs;
  if (!containsVar(n)) return null; // x を含まない
  switch (n.t) {
    case 'neg':
      return solveFor(n.a, neg(rhs));
    case 'add': {
      const aHas = containsVar(n.a), bHas = containsVar(n.b);
      if (aHas && !bHas) return solveFor(n.a, sub(rhs, n.b));
      if (!aHas && bHas) return solveFor(n.b, sub(rhs, n.a));
      return null;
    }
    case 'mul': {
      const aHas = containsVar(n.a), bHas = containsVar(n.b);
      if (aHas && !bHas) return solveFor(n.a, div(rhs, n.b));
      if (!aHas && bHas) return solveFor(n.b, div(rhs, n.a));
      return null;
    }
    case 'div': {
      const aHas = containsVar(n.a), bHas = containsVar(n.b);
      if (aHas && !bHas) return solveFor(n.a, mul(rhs, n.b));       // 分子に x
      if (!aHas && bHas) return solveFor(n.b, div(n.a, rhs));       // 分母に x: a/b=y → b=a/y
      // 両側に x（x/(x+1) など）
      const N = toPoly(n.a), D = toPoly(n.b);
      if (!N || !D || D.length < 2) return null;
      // 一次分数式 (a x + b)/(c x + d) は x = (b - d y)/(c y - a) で解ける
      if (polyDeg(N) <= 1 && polyDeg(D) <= 1) {
        const a = N.length > 1 ? N[1] : 0, b = N[0] || 0;
        const c = D.length > 1 ? D[1] : 0, d = D[0] || 0;
        if (Math.abs(c) > 1e-12) {
          // x = (d·y − b)/(a − c·y)
          const num = sub(mul(rhs, C(d)), C(b));
          const den = sub(C(a), mul(rhs, C(c)));
          return div(num, den);
        }
      }
      // それ以外は多項式除算で分解してから解く
      const q = polyGuardedDivide(N, D);
      if (!q) return null;
      const qn = polyToNode(q.quot);   // 整式部分
      const rn = polyToNode(q.rem);    // 余り
      // n = qn + rn/D → rn/D = y - qn
      return solveForDiv(divRaw(rn, n.b), sub(rhs, qn));
    }
    case 'exp':
      return solveFor(n.a, logN(rhs));
    case 'log':
      return solveFor(n.a, expN(rhs));
    case 'sqrt':
      return solveFor(n.a, pow(rhs, C(2)));
    case 'pow': {
      const baseHas = containsVar(n.a), expHas = containsVar(n.b);
      if (baseHas && !expHas) {
        // x^n = y → x = y^{1/n}（n乗根）
        if (isNum(n.b) && n.b.v !== 0) return solveFor(n.a, pow(rhs, C(round15(1 / n.b.v))));
        // 一般の指数（x^{g(y)} など）は指数関数に帰着できないので不可
        return null;
      }
      if (!baseHas && expHas) {
        // a^x = y → x = log_a y（底が正の定数のときのみ）
        const b = evalN(n.a, 0);
        if (Number.isFinite(b) && b > 0 && Math.abs(b - 1) > 1e-12) {
          return solveFor(n.b, div(logN(rhs), logN(n.a)));
        }
        return null;
      }
      return null;
    }
    case 'inv': {
      // f⁻¹(x) = y ⇔ f(y) = x
      return solveFor(n.f, div(C(1), rhs));
    }
    default:
      return null;
  }
}

// a/b = rhs を x について解く（分母に x がある場合も含む）
function solveForDiv(fr, rhs) {
  const aHas = containsVar(fr.a), bHas = containsVar(fr.b);
  if (aHas && !bHas) return solveFor(fr.a, mul(rhs, fr.b));
  if (!aHas && bHas) return solveFor(fr.b, div(fr.a, rhs));
  return null;
}

// 多項式除算（余り付き）: N = quot·D + rem
function polyGuardedDivide(N0, D0) {
  const sc = polyScaleToInt(N0), sd = polyScaleToInt(D0);
  let N = sc.poly, D = sd.poly;
  // N/D = (N_int/kN) / (D_int/kD) = (kD/kN)·(N_int/D_int)
  const factor = sd.k / sc.k;
  const dn = polyDeg(D);
  if (dn < 1) return null;
  const lead = D[dn];
  let rem = [...N];
  const quot = new Array(Math.max(1, polyDeg(N) - dn + 1)).fill(0);
  for (let guard = 0; guard < 40; guard++) {
    const d = polyDeg(rem);
    if (d < dn) break;
    const c = rem[d] / lead;
    if (!Number.isFinite(c) || Math.abs(c) < 1e-12) break;
    quot[d - dn] += c;
    for (let i = 0; i <= dn; i++) rem[d - dn + i] -= c * D[i];
    rem = polyTrim(rem);
  }
  rem = polyTrim(rem);
  if (polyDeg(rem) >= dn) return null;
  return { quot: polyTrim(quot).map((v) => v * factor), rem: polyTrim(rem).map((v) => v * factor) };
}

// 構成した逆関数の数値検証: g(y) を f に通すと y に戻るか
function verifyInverse(f, g) {
  let ok = 0;
  for (const x0 of [-4, -3, -2, -1.3, -0.7, -0.3, 0.3, 0.7, 1.3, 2, 3, 4]) {
    const y = evalN(f, x0);
    if (!Number.isFinite(y)) continue;
    if (Math.abs(y) > 1e6) continue;
    const back = evalN(g, y);
    if (!Number.isFinite(back)) continue;
    if (Math.abs(back - x0) > 1e-6 * Math.max(1, Math.abs(x0))) return false;
    ok++;
  }
  return ok >= 4;
}

export function makeInverse(n) {
  if (n.t === 'c') return { kind: 'foul', reason: '定数関数に逆関数は存在しません' };
  if (key(n) === 'x') return { kind: 'ok', node: X() };
  // 1) 初等関数の範囲で解けるか
  const sol = solveFor(n, X());
  if (sol) {
    // 初等関数の範囲で解けたら、単調性と数値の両方で確認してから採用する
    const g = simp(sol);
    const dir = monotonicDir(n);
    if ((dir === 1 || dir === -1) && verifyInverse(n, g)) return { kind: 'ok', node: g };
  }
  // 2) 解けない → 単調性の理由を返す
  const chk = inverseFoul(n);
  if (chk.foul) return { kind: 'foul', reason: chk.reason };
  return { kind: 'foul', reason: '逆関数を初等的な式で表せません（この形は解けない）' };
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
