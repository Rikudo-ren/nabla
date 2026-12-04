// ai.js — CPU 思考（難易度別）
import { toLatex } from './math.js';
import { ALL_CARDS } from './cards.js';
import { applyMove } from './game.js';

const FIELDS = (f) => ({ playerField: f.playerField, cpuField: f.cpuField });

/** move を適用した結果の場を得る（反則なら foul 付き） */
export function simulate(state, move) {
  const r = applyMove({
    playerField: state.playerField,
    cpuField: state.cpuField,
  }, move);
  return {
    foul: !!r.foul,
    reason: r.reason,
    pf: r.fields.playerField,
    cf: r.fields.cpuField,
  };
}

/** CPU 視点の評価（高いほど CPU 有利） */
export function evaluate(pf, cf) {
  if (cf.length === 0) return -100000;       // CPU の場が空 → 敗北
  if (pf.length === 0) return 100000;        // 相手の場が空 → 勝利
  // 次元差が本質。山札切れの判定も次元の大小。
  let s = (cf.length - pf.length) * 100;
  // 相手を 0 次元に近づける手をわずかに優遇
  if (pf.length === 1) s += 25;
  if (cf.length === 1) s -= 15;
  return s;
}

/* ---------- 手札ユーティリティ ---------- */
const countType = (hand, id) => hand.filter((c) => c.typeId === id).length;
const firstUid = (hand, id) => (hand.find((c) => c.typeId === id) || {}).uid || null;
const uidsOf = (hand, id, n) => hand.filter((c) => c.typeId === id).slice(0, n).map((c) => c.uid);
const funcTypes = (hand) => [...new Set(hand.filter((c) => ALL_CARDS[c.typeId].kind === 'func').map((c) => c.typeId))];

/* ---------- 合法手の列挙 ---------- */
export function genMoves(state, hand, side = 'cpu') {
  const moves = [];
  const both = [
    { side: 'player', field: state.playerField },
    { side: 'cpu', field: state.cpuField },
  ];
  const targets = [];
  for (const { side: s, field } of both) {
    field.forEach((_, index) => targets.push({ side: s, index }));
  }
  const fts = funcTypes(hand);

  // 基底の追加（自分 / 相手の両方）
  for (const ft of fts) {
    for (const s of ['player', 'cpu']) {
      moves.push({ kind: 'add', funcType: ft, target: { side: s, index: 0 }, cardUids: [firstUid(hand, ft)] });
    }
  }

  if (countType(hand, 'nabla')) {
    for (const s of ['player', 'cpu']) moves.push({ kind: 'nabla', target: { side: s, index: 0 }, cardUids: [firstUid(hand, 'nabla')] });
  }
  if (countType(hand, 'delta')) {
    for (const s of ['player', 'cpu']) moves.push({ kind: 'delta', target: { side: s, index: 0 }, cardUids: [firstUid(hand, 'delta')] });
  }

  for (const t of targets) {
    const nd = Math.min(countType(hand, 'ddx'), 3);
    for (let c = 1; c <= nd; c++) moves.push({ kind: 'ddx', count: c, target: t, cardUids: uidsOf(hand, 'ddx', c) });
    const ni = Math.min(countType(hand, 'int'), 3);
    for (let c = 1; c <= ni; c++) moves.push({ kind: 'int', count: c, target: t, cardUids: uidsOf(hand, 'int', c) });

    if (countType(hand, 'mul')) {
      for (const ft of fts) moves.push({ kind: 'mul', funcTypes: [ft], target: t, cardUids: [firstUid(hand, 'mul'), firstUid(hand, ft)] });
    }
    if (countType(hand, 'div')) {
      for (const ft of fts) {
        if (ft === 'f0') continue;
        moves.push({ kind: 'div', funcTypes: [ft], target: t, cardUids: [firstUid(hand, 'div'), firstUid(hand, ft)] });
      }
    }
    if (countType(hand, 'limInf')) moves.push({ kind: 'lim', limitKind: 'inf', target: t, cardUids: [firstUid(hand, 'limInf')] });
    if (countType(hand, 'limNegInf')) moves.push({ kind: 'lim', limitKind: '-inf', target: t, cardUids: [firstUid(hand, 'limNegInf')] });
    if (countType(hand, 'lim0')) moves.push({ kind: 'lim', limitKind: '0', target: t, cardUids: [firstUid(hand, 'lim0')] });
    if (countType(hand, 'limsup')) moves.push({ kind: 'lim', limitKind: 'limsup', target: t, cardUids: [firstUid(hand, 'limsup')] });
    if (countType(hand, 'liminf')) moves.push({ kind: 'lim', limitKind: 'liminf', target: t, cardUids: [firstUid(hand, 'liminf')] });
    if (countType(hand, 'sqrt')) moves.push({ kind: 'sqrt', target: t, cardUids: [firstUid(hand, 'sqrt')] });
    if (countType(hand, 'inv')) moves.push({ kind: 'inv', target: t, cardUids: [firstUid(hand, 'inv')] });
    if (countType(hand, 'log')) moves.push({ kind: 'log', target: t, cardUids: [firstUid(hand, 'log')] });
  }

  return moves.filter((m) => !simulate(state, m).foul);
}

/* ---------- 指し手の選択 ---------- */
export function chooseCpuMove(state, hand, difficulty) {
  const moves = genMoves(state, hand, 'cpu');
  if (!moves.length) return { kind: 'discard', cardUids: hand.length ? [hand[0].uid] : [] };

  const scored = moves.map((m) => {
    const r = simulate(state, m);
    return { m, r, s: evaluate(r.pf, r.cf) };
  });

  if (difficulty === 'easy') {
    // ほぼランダム。勝てる手だけ 25% で拾う。
    const wins = scored.filter((x) => x.s >= 100000);
    if (wins.length && Math.random() < 0.25) return wins[0].m;
    // 自滅手（自分の場を空にする）は避ける
    const safe = scored.filter((x) => x.s > -100000);
    const pool = safe.length ? safe : scored;
    return pool[Math.floor(Math.random() * pool.length)].m;
  }

  if (difficulty === 'normal') {
    scored.sort((a, b) => b.s - a.s);
    const top = scored.slice(0, Math.min(3, scored.length));
    return top[Math.floor(Math.random() * top.length)].m;
  }

  // hard: 2 手読み
  let best = null;
  let bestScore = -Infinity;
  for (const { m, r } of scored) {
    if (r.pf.length === 0) return m; // 即勝ち
    if (r.cf.length === 0) continue;
    // 相手の手札を仮定できないため、同じ手札で相手の最善手を近似
    const replies = genMoves({ playerField: r.pf, cpuField: r.cf }, hand, 'player');
    let worst = evaluate(r.pf, r.cf);
    for (const rm of replies) {
      const rr = simulate({ playerField: r.pf, cpuField: r.cf }, rm);
      const v = evaluate(rr.pf, rr.cf);
      if (v < worst) worst = v;
    }
    const score = evaluate(r.pf, r.cf) * 0.35 + worst * 0.65;
    if (score > bestScore) { bestScore = score; best = m; }
  }
  return best || scored[0].m;
}

/* ---------- ログ用テキスト ---------- */
export function moveToText(move, state) {
  const target = (t) => {
    const field = t.side === 'player' ? state.playerField : state.cpuField;
    const f = field[t.index];
    return f ? `\\(${toLatex(f)}\\)` : '—';
  };
  const who = (t) => (t.side === 'player' ? '自分の' : '相手の');
  const funcs = (list) => list.map((ft) => `\\(${ALL_CARDS[ft].latex}\\)`).join(' ');
  switch (move.kind) {
    case 'add': return `${who(move.target)}の場に基底 \\(${ALL_CARDS[move.funcType].latex}\\) を追加`;
    case 'nabla': return `${who(move.target)}の場の全基底に \\(\\nabla\\)`;
    case 'delta': return `${who(move.target)}の場の全基底に \\(\\triangle\\)`;
    case 'ddx': return `${target(move.target)} を ${move.count > 1 ? `${move.count} 回` : ''}微分`;
    case 'int': return `${target(move.target)} を ${move.count > 1 ? `${move.count} 回` : ''}積分`;
    case 'mul': return `${target(move.target)} に ${funcs(move.funcTypes)} を乗じる`;
    case 'div': return `${target(move.target)} を ${funcs(move.funcTypes)} で割る`;
    case 'lim': {
      const sym = { inf: '\\lim_{x\\to+\\infty}', '-inf': '\\lim_{x\\to-\\infty}', '0': '\\lim_{x\\to 0}', limsup: '\\limsup_{x\\to+\\infty}', liminf: '\\liminf_{x\\to+\\infty}' }[move.limitKind];
      return `\\(${sym}\\) を ${target(move.target)} に適用`;
    }
    case 'sqrt': return `${target(move.target)} の平方根をとる`;
    case 'inv': return `${target(move.target)} の逆関数をとる`;
    case 'log': return `${target(move.target)} の対数をとる`;
    case 'discard': return '1 枚捨ててパス';
    default: return '操作';
  }
}
