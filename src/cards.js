// cards.js — カード定義とデッキ構成
export const FUNC_CARDS = {
  f1:   { id: 'f1',   name: '1',      latex: '1',       kind: 'func', desc: '関数 1' },
  f0:   { id: 'f0',   name: '0',      latex: '0',       kind: 'func', desc: '関数 0（場に入れてもすぐ消える）' },
  fx:   { id: 'fx',   name: 'x',      latex: 'x',       kind: 'func', desc: '関数 x' },
  fx2:  { id: 'fx2',  name: 'x²',     latex: 'x^{2}',   kind: 'func', desc: '関数 x²' },
  fex:  { id: 'fex',  name: 'eˣ',     latex: 'e^{x}',   kind: 'func', desc: '関数 eˣ' },
  fsin: { id: 'fsin', name: 'sin x',  latex: '\\sin x', kind: 'func', desc: '関数 sin x' },
  fcos: { id: 'fcos', name: 'cos x',  latex: '\\cos x', kind: 'func', desc: '関数 cos x' },
};
export const OP_CARDS = {
  nabla: { id: 'nabla', name: '∇', latex: '\\nabla', kind: 'op', desc: '全基底を x で一回微分（両場）' },
  delta: { id: 'delta', name: '△', latex: '\\triangle', kind: 'op', desc: '全基底を x で二回微分（両場）' },
  ddx:   { id: 'ddx',   name: 'd/dx', latex: '\\frac{d}{dx}', kind: 'op', desc: '一基底を x で微分' },
  int:   { id: 'int',   name: '∫', latex: '\\int', kind: 'op', desc: '一基底を x で積分' },
  mul:   { id: 'mul',   name: '×', latex: '\\times', kind: 'op', desc: '一基底に手札関数を乗じる' },
  div:   { id: 'div',   name: '÷', latex: '\\div', kind: 'op', desc: '一基底を手札関数で割る' },
  limInf:{ id: 'limInf',name: 'lim→+∞', latex: '\\lim_{x\\to+\\infty}', kind: 'op', desc: 'x→+∞ の極限' },
  limNegInf:{ id: 'limNegInf', name: 'lim→−∞', latex: '\\lim_{x\\to-\\infty}', kind: 'op', desc: 'x→−∞ の極限' },
  lim0:  { id: 'lim0',  name: 'lim→0', latex: '\\lim_{x\\to 0}', kind: 'op', desc: 'x→0 の極限' },
  limsup:{ id: 'limsup',name: 'limsup', latex: '\\limsup_{x\\to+\\infty}', kind: 'op', desc: 'x→+∞ の上限' },
  liminf:{ id: 'liminf',name: 'liminf', latex: '\\liminf_{x\\to+\\infty}', kind: 'op', desc: 'x→+∞ の下限' },
  sqrt:  { id: 'sqrt',  name: '√', latex: '\\sqrt{\\phantom{x}}', kind: 'op', desc: '平方根を取る' },
  inv:   { id: 'inv',   name: 'f⁻¹', latex: 'f^{-1}', kind: 'op', desc: '逆関数を取る' },
  log:   { id: 'log',   name: 'log', latex: '\\log', kind: 'op', desc: '対数を取る（罠）' },
};
export const ALL_CARDS = { ...FUNC_CARDS, ...OP_CARDS };

// デッキ構成（PDF に枚数記載がないため、デジタル版の標準構成）
export const DECK_COMPOSITION = {
  f1: 4, f0: 2, fx: 4, fx2: 4, fex: 3, fsin: 3, fcos: 3,
  nabla: 2, delta: 2, ddx: 4, int: 4, mul: 4, div: 4,
  limInf: 3, limNegInf: 2, lim0: 3, limsup: 2, liminf: 2,
  sqrt: 2, inv: 2, log: 2,
};
export function buildDeck() {
  const deck = [];
  let uid = 0;
  for (const [typeId, count] of Object.entries(DECK_COMPOSITION)) {
    for (let i = 0; i < count; i++) deck.push({ uid: `c${uid++}`, typeId });
  }
  // シャッフル
  for (let i = deck.length - 1; i > 0; i--) {
    const j = Math.floor(Math.random() * (i + 1));
    [deck[i], deck[j]] = [deck[j], deck[i]];
  }
  return deck;
}
