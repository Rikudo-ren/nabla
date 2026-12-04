import katex from 'katex';
import 'katex/dist/katex.min.css';
import './style.css';

import { toLatex } from './math.js';
import { ALL_CARDS, buildDeck } from './cards.js';
import { applyMove, initialField } from './game.js';
import { chooseCpuMove, moveToText } from './ai.js';

const tex = (t, display = false) =>
  katex.renderToString(t, { throwOnError: false, displayMode: display, output: 'html' });

/* ============================ 状態 ============================ */
const DIFFICULTIES = [
  {
    id: 'easy', num: 'Ⅰ', name: '入門', latin: 'Introductory',
    desc: '一手の結果を読まず、直感で選ぶ。はじめての対局に。',
  },
  {
    id: 'normal', num: 'Ⅱ', name: '標準', latin: 'Standard',
    desc: '一手の次元差を評価して選ぶ。標準的な読み。',
  },
  {
    id: 'hard', num: 'Ⅲ', name: '上級', latin: 'Advanced',
    desc: '二手読み。こちらの最善応手まで想定して場を削る。',
  },
];

let uidCounter = 0;
const nid = () => `u${uidCounter++}`;

const S = {
  screen: 'title',
  difficulty: 'normal',
  fields: { player: initialField(), cpu: initialField() },
  hands: { player: [], cpu: [] },
  deck: [],
  turn: 'player',
  pending: null,
  log: [],
  gameOver: null,
  busy: false,
  turnCount: 0,
  toast: null,
  modal: null,
  confirm: null,
  flash: [],   // 直前に変化した基底
};

const ownerName = (o) => (o === 'player' ? 'あなた' : 'CPU');

/* ============================ ゲーム開始 ============================ */
function newGame(difficulty) {
  const deck = buildDeck().map((c) => ({ ...c, uid: nid() }));
  S.difficulty = difficulty;
  S.fields = { player: initialField(), cpu: initialField() };
  S.hands = { player: deck.splice(0, 7), cpu: deck.splice(0, 7) };
  S.deck = deck;
  S.turn = 'player';
  S.pending = null;
  S.log = [];
  S.gameOver = null;
  S.busy = false;
  S.turnCount = 1;
  S.screen = 'game';
  S.flash = [];
  S.modal = null;
  pushLog('system', `${DIFFICULTIES.find((d) => d.id === difficulty).name}（${DIFFICULTIES.find((d) => d.id === difficulty).latin}）で開始`);
  render();
}

function md(text) {
  // \( ... \) を KaTeX に変換
  return text.replace(/\\\((.+?)\\\)/g, (_, t) => tex(t.trim()));
}

function pushLog(who, text) {
  S.log.unshift({ who, html: md(text) });
  if (S.log.length > 60) S.log.pop();
}

function showToast(html, kind = '') {
  S.toast = { msg: html, kind, id: Date.now() };
  render();
  const id = S.toast.id;
  setTimeout(() => {
    if (S.toast && S.toast.id === id) { S.toast = null; render(); }
  }, 2600);
}

/* ============================ 手の実行 ============================ */
function handOf(side) { return S.hands[side]; }

function buildMove(p) {
  switch (p.op) {
    case 'add': return { kind: 'add', funcType: p.funcType, target: p.target, cardUids: p.cardUids };
    case 'nabla': return { kind: 'nabla', target: p.target, cardUids: p.cardUids };
    case 'delta': return { kind: 'delta', target: p.target, cardUids: p.cardUids };
    case 'ddx': return { kind: 'ddx', count: p.count, target: p.target, cardUids: p.cardUids };
    case 'int': return { kind: 'int', count: p.count, target: p.target, cardUids: p.cardUids };
    case 'mul': return { kind: 'mul', funcTypes: p.funcTypes, target: p.target, cardUids: p.cardUids };
    case 'div': return { kind: 'div', funcTypes: p.funcTypes, target: p.target, cardUids: p.cardUids };
    case 'lim': return { kind: 'lim', limitKind: p.limitKind, target: p.target, cardUids: p.cardUids };
    case 'sqrt': return { kind: 'sqrt', target: p.target, cardUids: p.cardUids };
    case 'inv': return { kind: 'inv', target: p.target, cardUids: p.cardUids };
    case 'log': return { kind: 'log', target: p.target, cardUids: p.cardUids };
    case 'discard': return { kind: 'discard', cardUids: p.cardUids };
    default: return null;
  }
}

function fieldsForEngine() {
  return { playerField: S.fields.player, cpuField: S.fields.cpu };
}

function removeFromHand(side, uids) {
  const set = new Set(uids);
  S.hands[side] = S.hands[side].filter((c) => !set.has(c.uid));
}

function draw(side, n) {
  for (let i = 0; i < n && S.deck.length; i++) S.hands[side].push(S.deck.shift());
}

/** 手を実行。反則なら敗北。 */
function commit(side, move, { silent = false } = {}) {
  const engineFields = {
    playerField: S.fields.player,
    cpuField: S.fields.cpu,
  };
  const res = applyMove(engineFields, move);
  const uids = move.cardUids || [];

  if (res.foul) {
    // 反則行為 → 行為者が敗北
    removeFromHand(side, uids);
    pushLog(side, `反則 — ${res.reason}`);
    endGame(side === 'player' ? 'cpu' : 'player', 'foul', res.reason);
    return false;
  }

  const before = { player: engineFields.playerField, cpu: engineFields.cpuField };
  S.fields.player = res.fields.playerField;
  S.fields.cpu = res.fields.cpuField;
  removeFromHand(side, uids);
  draw(side, uids.length);

  // 変化した基底をハイライト（同一 position で式が変わった / 新規追加された）
  S.flash = [];
  const sides = ['player', 'cpu'];
  for (const side of sides) {
    const b = before[side].map((n) => toLatex(n));
    const a = S.fields[side].map((n) => toLatex(n));
    a.forEach((t, i) => {
      if (b[i] === undefined) S.flash.push({ side, index: i });
      else if (b[i] !== t) S.flash.push({ side, index: i });
    });
  }

  // ログ
  const text = moveToText(move, beforePlayerState(before));
  pushLog(side, text);
  for (const ev of res.events) {
    if (ev.type === 'removed' && ev.reason === 'zero') {
      pushLog(side, `\\(${toLatex(ev.node)}\\) は値が 0 になったため場から消滅`);
    }
    if (ev.type === 'removed' && ev.reason === 'dependent') {
      pushLog(side, `線形従属 — \\(${toLatex(ev.node)}\\) を除去`);
    }
    if (ev.type === 'diverged') {
      pushLog(side, `\\(${toLatex(ev.before)}\\) は発散し、場から消滅`);
    }
  }



  // 勝敗判定
  if (S.fields.cpu.length === 0) { endGame('player', 'dimension'); return true; }
  if (S.fields.player.length === 0) { endGame('cpu', 'dimension'); return true; }

  // 山札切れ（引ききった直後）: 次元の大きい方の勝ち、等しければ引き分け
  if (S.deck.length === 0) {
    const pd = S.fields.player.length, cd = S.fields.cpu.length;
    if (pd !== cd) { endGame(pd > cd ? 'player' : 'cpu', 'deck'); return true; }
    S.gameOver = {
      winner: 'draw', how: 'deck', turns: S.turnCount,
      playerDim: pd, cpuDim: cd, difficulty: S.difficulty,
    };
    S.pending = null;
    S.busy = true;
    S.modal = 'result';
    render();
    return false;
  }
  return true;
}

function beforePlayerState(f) {
  return { playerField: f.player, cpuField: f.cpu };
}

function endGame(winner, how, reason) {
  S.gameOver = {
    winner, how, reason,
    turns: S.turnCount,
    playerDim: S.fields.player.length,
    cpuDim: S.fields.cpu.length,
    difficulty: S.difficulty,
  };
  S.pending = null;
  S.busy = true;
  S.modal = 'result';
  render();
}

/* ============================ ターン進行 ============================ */
function nextTurn() {
  S.pending = null;
  S.busy = false;
  S.turnCount++;
  // 山札切れ判定: 次元の大きい方の勝ち、等しければ引き分け
  if (S.deck.length === 0) {
    const pd = S.fields.player.length, cd = S.fields.cpu.length;
    if (pd !== cd) { endGame(pd > cd ? 'player' : 'cpu', 'deck'); return; }
    S.gameOver = {
      winner: 'draw', how: 'deck', turns: S.turnCount,
      playerDim: pd, cpuDim: cd, difficulty: S.difficulty,
    };
    S.busy = true;
    render();
    return;
  }
  S.turn = S.turn === 'player' ? 'cpu' : 'player';
  render();
  if (S.turn === 'cpu') setTimeout(cpuTurn, 620);
}

function cpuTurn() {
  if (S.gameOver || S.turn !== 'cpu' || S.modal) return;
  S.busy = true;
  S.pending = null;
  render();

  const state = { playerField: S.fields.player, cpuField: S.fields.cpu };
  const hand = S.hands.cpu;
  let move;
  try {
    move = chooseCpuMove(state, hand, S.difficulty);
  } catch (e) {
    console.error(e);
    move = { kind: 'discard', cardUids: hand.length ? [hand[0].uid] : [] };
  }
  // AI の指し手のカード uid を現在の手札のものへ補正
  move = repairMoveUids(move, hand);

  setTimeout(() => {
    const before = { playerField: S.fields.player, cpuField: S.fields.cpu };
    const ok = commit('cpu', move);
    if (!ok) return;
    if (S.gameOver) return;
    showToast(md(moveToText(move, before)), 'good');
    nextTurn();
  }, 780);
}

/** AI が返した uid を実手札に合わせて補正 */
function repairMoveUids(move, hand) {
  const need = (typeId, n) => hand.filter((c) => c.typeId === typeId).slice(0, n).map((c) => c.uid);
  const m = { ...move, cardUids: [] };
  switch (move.kind) {
    case 'add': m.cardUids = need(move.funcType, 1); break;
    case 'ddx': m.cardUids = need('ddx', move.count || 1); m.count = Math.max(1, m.cardUids.length); break;
    case 'int': m.cardUids = need('int', move.count || 1); m.count = Math.max(1, m.cardUids.length); break;
    case 'mul': m.cardUids = [...need('mul', 1), ...move.funcTypes.flatMap((ft) => need(ft, 1))]; break;
    case 'div': m.cardUids = [...need('div', 1), ...move.funcTypes.flatMap((ft) => need(ft, 1))]; break;
    case 'lim': {
      const t = move.limitKind === 'limsup' ? 'limsup' : move.limitKind === 'liminf' ? 'liminf'
        : move.limitKind === '-inf' ? 'limNegInf' : move.limitKind === '0' ? 'lim0' : 'limInf';
      m.cardUids = need(t, 1);
      break;
    }
    case 'nabla': m.cardUids = need('nabla', 1); break;
    case 'delta': m.cardUids = need('delta', 1); break;
    case 'sqrt': m.cardUids = need('sqrt', 1); break;
    case 'inv': m.cardUids = need('inv', 1); break;
    case 'log': m.cardUids = need('log', 1); break;
    case 'discard': m.cardUids = hand.length ? [hand[0].uid] : []; break;
    default: break;
  }
  return m;
}

/* ============================ プレイヤー操作 ============================ */
function selectCard(card) {
  if (S.gameOver || S.busy || S.turn !== 'player') return;
  const def = ALL_CARDS[card.typeId];
  const p = S.pending;

  // 関数カードの複数選択（× ÷ の最中）
  if (p && (p.op === 'mul' || p.op === 'div')) {
    if (def.kind === 'func') {
      const i = p.funcTypes.indexOf(card.typeId);
      if (i >= 0) {
        p.funcTypes.splice(i, 1);
        p.cardUids = p.cardUids.filter((u) => u !== card.uid);
      } else {
        p.funcTypes.push(card.typeId);
        p.cardUids.push(card.uid);
      }
      render();
    }
    return;
  }
  if (p) return; // 他の操作中は無視

  if (def.kind === 'func') {
    S.pending = { op: 'add', funcType: card.typeId, cardUids: [card.uid], target: null };
    // 1 手番 1 枚のため、他の選択は解除
  } else {
    const base = { cardUids: [card.uid], target: null };
    switch (card.typeId) {
      case 'nabla': S.pending = { op: 'nabla', ...base }; break;
      case 'delta': S.pending = { op: 'delta', ...base }; break;
      case 'ddx': S.pending = { op: 'ddx', count: 1, ...base }; break;
      case 'int': S.pending = { op: 'int', count: 1, ...base }; break;
      case 'mul': S.pending = { op: 'mul', funcTypes: [], ...base }; break;
      case 'div': S.pending = { op: 'div', funcTypes: [], ...base }; break;
      case 'limInf': S.pending = { op: 'lim', limitKind: 'inf', ...base }; break;
      case 'limNegInf': S.pending = { op: 'lim', limitKind: '-inf', ...base }; break;
      case 'lim0': S.pending = { op: 'lim', limitKind: '0', ...base }; break;
      case 'limsup': S.pending = { op: 'lim', limitKind: 'limsup', ...base }; break;
      case 'liminf': S.pending = { op: 'lim', limitKind: 'liminf', ...base }; break;
      case 'sqrt': S.pending = { op: 'sqrt', ...base }; break;
      case 'inv': S.pending = { op: 'inv', ...base }; break;
      case 'log': S.pending = { op: 'log', ...base }; break;
      default: S.pending = null;
    }
  }
  render();
}

function pickTarget(side, index) {
  const p = S.pending;
  if (!p) return;
  if (!['add', 'nabla', 'delta', 'ddx', 'int', 'mul', 'div', 'lim', 'sqrt', 'inv', 'log'].includes(p.op)) return;
  if (p.op === 'add' || p.op === 'nabla' || p.op === 'delta') return; // 場を選ぶだけ
  p.target = { side, index };
  render();
}

function cancelPending() {
  S.pending = null;
  render();
}

const NEEDS_BASIS = ['ddx', 'int', 'mul', 'div', 'lim', 'sqrt', 'inv', 'log'];
const NEEDS_SIDE = ['add', 'nabla', 'delta'];

function currentMove() {
  const p = S.pending;
  if (!p) return null;
  if (NEEDS_BASIS.includes(p.op) && !p.target) return null;
  if (NEEDS_SIDE.includes(p.op) && !p.target) return null;
  if ((p.op === 'mul' || p.op === 'div') && p.funcTypes.length === 0) return null;
  return buildMove(p);
}

function previewFoul(move) {
  if (!move) return null;
  const r = applyMove(fieldsForEngine(), move);
  return r.foul ? r.reason : null;
}

function executeMove() {
  const move = currentMove();
  if (!move) return;
  const foul = previewFoul(move);
  if (foul) {
    S.confirm = { move, foul };
    render();
    return;
  }
  S.busy = true;
  S.pending = null;
  render();
  const ok = commit('player', move);
  if (!ok) return;
  if (S.gameOver) return;
  setTimeout(() => {
    if (S.gameOver) return;
    nextTurn();
  }, 380);
}

function discardOne() {
  const hand = S.hands.player;
  if (!hand.length) {
    S.busy = true;
    pushLog('player', '手札がないためパス');
    if (S.deck.length) S.hands.player.push(S.deck.shift());
    render();
    setTimeout(() => { if (!S.gameOver) nextTurn(); }, 320);
    return;
  }
  const card = hand[0];
  S.busy = true;
  S.pending = null;
  commit('player', { kind: 'discard', cardUids: [card.uid] });
  if (S.gameOver) return;
  setTimeout(() => { if (!S.gameOver) nextTurn(); }, 200);
}

/* ============================ 描画 ============================ */
function render() {
  const app = document.getElementById('app');
  app.innerHTML = S.screen === 'title' ? renderTitle() : renderGame();
  bind();
  if (S.modal || S.confirm) {
    app.insertAdjacentHTML('beforeend', renderModal());
    bindModal();
  }
  if (S.toast) {
    app.insertAdjacentHTML('beforeend', `<div class="toast ${S.toast.kind}">${S.toast.msg}</div>`);
  }
}

/* ---------- タイトル ---------- */
function renderTitle() {
  return `
  <div class="title-screen">
    <div class="title-top">
      <span><b>∇</b> &nbsp;A Mathematical Card Game</span>
      <span>Edition Ⅰ &nbsp;·&nbsp; Digital</span>
    </div>

    <div class="title-main">
      <div class="wordmark">
        <div class="seal">${tex('\\nabla')}</div>
        <span class="glyph">${tex('\\nabla')}</span>
        <div class="title-rule"></div>
        <h1>ナブラ演算子ゲーム</h1>
        <div class="latin">Nabla Operator Game</div>
        <p class="lede">
          場に並ぶ基底 <em>1, x, x²</em>。手札は微分・積分・極限の演算子。
          一手ごとに相手の場の次元を削り、<em>0 次元</em>に追い込んだ者が勝つ。
          計算の責任は、演算した者にある。
        </p>

        <div class="specimen">
          <div class="specimen-head">
            <span>初期配置</span>
            <span class="rule"></span>
            <span>Initial position — 3 dimensions</span>
          </div>
          <div class="specimen-row">
            ${['1', 'x', 'x^{2}'].map((t) => `<span class="chip">${tex(t)}</span>`).join('')}
            <span class="specimen-op">${tex('\\overset{\\nabla}{\\longrightarrow}')}</span>
            <span class="chip muted">${tex('0')}</span>
            <span class="specimen-note">${tex('\\nabla(x^{2})=2x')}</span>
          </div>
          <div class="specimen-foot">
            基底が 0・発散・線形従属になると、場から消える。 — 全 61 枚 / 互いに 7 枚を引いて開始
          </div>
        </div>
      </div>

      <div class="menu">
        <h2>Difficulty</h2>
        <div class="sub">CPU の強さを選ぶ</div>
        <div class="diff-list">
          ${DIFFICULTIES.map((d) => `
            <button class="diff" data-diff="${d.id}" data-desc="${d.desc}">
              <span class="num">${d.num}</span>
              <span class="nm">${d.name}<small>${d.latin}</small></span>
              <span class="arrow">→</span>
            </button>`).join('')}
        </div>
        <p class="diff-note" id="diff-note">${DIFFICULTIES[1].desc}</p>
        <div class="menu-actions">
          <button class="ghost" data-open="rules">遊び方・演算子一覧</button>
          <button class="ghost" data-open="about">このゲームについて</button>
        </div>
      </div>
    </div>

    <div class="title-foot">
      <span>ナブラ演算子ゲーム — Digital Edition</span>
      <span>${tex('\\nabla f = \\left( \\dfrac{\\partial f}{\\partial x_1}, \\dots \\right)')}</span>
      <span>Designed for two minds</span>
    </div>
  </div>`;
}

/* ---------- ゲーム ---------- */
function renderGame() {
  const diff = DIFFICULTIES.find((d) => d.id === S.difficulty);
  const turnPill = S.gameOver
    ? '<span class="turn-pill">終局</span>'
    : S.turn === 'player'
      ? '<span class="turn-pill your">あなたの手番</span>'
      : '<span class="turn-pill thinking">CPU 思考中</span>';

  return `
  <div class="game">
    <div class="topbar">
      <div class="brand">
        <span class="g">${tex('\\nabla')}</span>
        <span class="t">ナブラ演算子ゲーム</span>
        <span class="v">− ${diff.name} −</span>
      </div>
      <div class="topbar-mid">
        <span class="hidden-sm">第 ${S.turnCount} 手</span>
        ${turnPill}
      </div>
      <div class="topbar-actions">
        <button class="icon-btn" data-open="rules" title="遊び方">?</button>
        <button class="icon-btn" data-act="quit" title="タイトルへ戻る">✕</button>
      </div>
    </div>

    <div class="board">
      <div class="arena">
        ${renderSide('cpu')}
        <div class="divider">場 &nbsp;·&nbsp; Field</div>
        ${renderSide('player')}
      </div>
      <aside class="sidepanel">
        <h3>Record</h3>
        <div class="log">
          ${S.log.map((l) => `<div class="log-item ${l.who}"><span class="k">${l.who === 'player' ? 'あなた' : l.who === 'cpu' ? 'CPU' : '—'}</span>${l.html}</div>`).join('')}
        </div>
        <div class="deck-info"><span>山札</span><span>${S.deck.length} 枚</span></div>
        <div class="deck-info"><span>相手の手札</span><span>${S.hands.cpu.length} 枚</span></div>
      </aside>
    </div>

    <div class="dock">
      ${renderTray()}
      <div class="dock-head">
        <span class="lbl">Your Hand — ${S.hands.player.length} cards</span>
        <span class="lbl">${S.turn === 'player' && !S.gameOver ? 'カードを選ぶ' : '待機'}</span>
      </div>
      <div class="hand">
        ${S.hands.player.map((c) => renderCard(c)).join('')}
      </div>
    </div>
  </div>`;
}

function renderSide(side) {
  const field = S.fields[side];
  const isCpu = side === 'cpu';
  const active = !S.gameOver && ((S.turn === 'cpu' && isCpu) || (S.turn === 'player' && !isCpu));
  const p = S.pending;
  const targetable = !!(p && (NEEDS_BASIS.includes(p.op) || NEEDS_SIDE.includes(p.op)));
  const sidePicked = !!(p && p.target && p.target.side === side && NEEDS_SIDE.includes(p.op));
  const dim = field.length;
  return `
  <section class="side ${side}">
    <div class="side-head ${active ? 'active' : ''}">
      <span class="who">${isCpu ? 'CPU' : 'You'}</span>
      <span class="dim">${dim} 次元</span>
      <span class="bar"></span>
      <span class="badge">${tex(`\\dim V = ${dim}`)}</span>
    </div>
    <div class="field ${targetable ? 'targetable' : ''} ${sidePicked ? 'drop-hint' : ''}" data-field="${side}">
      ${field.length === 0
        ? '<div class="empty-field">0 次元 — 基底なし</div>'
        : field.map((node, i) => {
          const isPicked = p && p.target && p.target.side === side && p.target.index === i;
          const changed = (S.flash || []).some((f) => f.side === side && f.index === i);
          const sx = toLatex(node);
          const big = sx.length > 22 ? 'big' : '';
          return `<div class="basis ${isPicked ? 'picked' : ''} ${changed ? 'flash' : ''}" data-basis="${side}" data-index="${i}">
            <span class="idx">${String.fromCharCode(97 + i)}</span>
            <span class="math ${big}">${tex(sx)}</span>
          </div>`;
        }).join('')}
    </div>
  </section>`;
}

function renderCard(card) {
  const def = ALL_CARDS[card.typeId];
  const isFunc = def.kind === 'func';
  const p = S.pending;
  const selected = p && p.cardUids.includes(card.uid);
  const clickable = !S.gameOver && !S.busy && S.turn === 'player';
  const disabled = !clickable || (p && !selected && !(isFunc && (p.op === 'mul' || p.op === 'div')));
  const label = isFunc ? 'F' : 'OP';
  const name = isFunc ? 'FUNCTION' : 'OPERATOR';
  return `
  <div class="card ${isFunc ? 'func' : 'op'} ${selected ? 'sel' : ''} ${disabled ? 'disabled' : ''}"
       data-card="${card.uid}" title="${def.desc}">
    <span class="corner">${label}</span>
    <span class="math">${tex(def.latex)}</span>
    <span class="name">${name}</span>
  </div>`;
}

function renderTray() {
  if (S.gameOver) {
    return `<div class="tray idle"><span class="hint">終局しました — 結果を確認してください。</span>
      <button class="btn" data-act="result">結果を見る</button></div>`;
  }
  if (S.turn !== 'player') {
    return `<div class="tray idle"><span class="hint">CPU が次の一手を読んでいます — <b>${'…'}</b></span></div>`;
  }
  const p = S.pending;
  if (!p) {
    return `<div class="tray idle">
      <span class="hint">手札からカードを選ぶ。<b>関数</b>を場に追加するか、<b>演算子</b>を作用させる。</span>
      <button class="btn quiet" data-act="discard">1 枚捨ててパス</button>
    </div>`;
  }

  const opLabel = {
    add: '基底の追加', nabla: '∇', delta: '△', ddx: 'd/dx', int: '∫',
    mul: '×', div: '÷', lim: 'lim', sqrt: '√', inv: 'f⁻¹', log: 'log',
  }[p.op];

  // 追加先 / 作用させる場の選択
  if (NEEDS_SIDE.includes(p.op) && !p.target) {
    return `<div class="tray">
      <span class="hint"><b>${opLabel}</b> — ${p.op === 'add' ? 'どちらの場に基底を追加する？（場をクリックしても選べる）' : 'どちらの場に作用させる？（場をクリックしても選べる）'}</span>
      <button class="btn" data-side="player">自分の場</button>
      <button class="btn" data-side="cpu">相手の場</button>
      <button class="btn quiet" data-act="cancel">戻る</button>
    </div>`;
  }

  // 場の選択後（全基底操作 / 基底の追加）
  if (NEEDS_SIDE.includes(p.op) && p.target) {
    const desc = p.op === 'add'
      ? `${ownerName(p.target.side)}の場に基底 \(${ALL_CARDS[p.funcType].latex}\) を追加する。`
      : `${ownerName(p.target.side)}の場の全基底に作用させる。`;
    return `<div class="tray">
      <span class="hint"><b>${opLabel}</b> — ${desc}</span>
      ${foulNote(p)}
      <button class="btn" data-act="execute">実行</button>
      <button class="btn quiet" data-act="cancel">戻る</button>
    </div>`;
  }

  // 基底の選択待ち
  if (NEEDS_BASIS.includes(p.op) && !p.target) {
    return `<div class="tray">
      <span class="hint"><b>${opLabel}</b> — 場の基底をひとつクリックして対象に選ぶ。</span>
      <button class="btn quiet" data-act="cancel">戻る</button>
    </div>`;
  }

  // 対象確定後
  if (p.op === 'mul' || p.op === 'div') {
    const need = p.funcTypes.length === 0;
    return `<div class="tray">
      <span class="hint"><b>${opLabel}</b> — ${need ? '乗じる／割る関数カードを手札から選ぶ（複数可）。' : `関数 ${p.funcTypes.map((f) => tex(ALL_CARDS[f].latex)).join(' ')} を適用。`}</span>
      ${foulNote(p)}
      <button class="btn" data-act="execute" ${need ? 'disabled' : ''}>実行</button>
      <button class="btn quiet" data-act="cancel">戻る</button>
    </div>`;
  }

  if (p.op === 'ddx' || p.op === 'int') {
    const avail = S.hands.player.filter((c) => c.typeId === p.op).length;
    return `<div class="tray">
      <span class="hint"><b>${opLabel}</b> — 同じ演算子カードを重ねて適用できる。</span>
      <div class="stepper">
        <button data-act="minus" ${p.count <= 1 ? 'disabled' : ''}>−</button>
        <span>${p.count} 回</span>
        <button data-act="plus" ${p.count >= Math.max(1, avail) ? 'disabled' : ''}>＋</button>
      </div>
      ${foulNote(p)}
      <button class="btn" data-act="execute">実行</button>
      <button class="btn quiet" data-act="cancel">戻る</button>
    </div>`;
  }

  return `<div class="tray">
    <span class="hint"><b>${opLabel}</b> を ${ownerName(p.target.side)}の基底に作用させる。</span>
    ${foulNote(p)}
    <button class="btn" data-act="execute">実行</button>
    <button class="btn quiet" data-act="cancel">戻る</button>
  </div>`;
}

function foulNote(p) {
  const move = buildMove(p);
  if (!move) return '';
  const foul = previewFoul(move);
  if (!foul) return '';
  return `<span class="hint foul-note">反則 — ${foul}（実行すると敗北）</span>`;
}

function confirmModal() {
  const { foul } = S.confirm;
  return `
  <div class="modal-wrap" data-confirm-close="1">
    <div class="modal" style="width:min(460px,100%)" data-stop="1">
      <div class="kicker" style="color:var(--seal)">Foul — Rule Violation</div>
      <h2>反則行為</h2>
      <p style="margin-top:12px">この操作は反則です。<br><b style="color:var(--seal)">${foul}</b></p>
      <p>反則を行ったプレイヤーはその場で敗北します。それでも実行しますか。</p>
      <div class="foot">
        <button class="btn quiet" data-confirm-close="1">やめる</button>
        <button class="btn" data-act="confirm-foul">反則を承知で実行</button>
      </div>
    </div>
  </div>`;
}

function renderModal() {
  if (S.confirm) return confirmModal();
  const m = S.modal;
  if (m === 'rules') return rulesModal();
  if (m === 'about') return aboutModal();
  if (m === 'result') return resultModal();
  return '';
}

function rulesModal() {
  return `
  <div class="modal-wrap" data-close="1">
    <div class="modal" data-stop="1">
      <button class="icon-btn close-x" data-close="1">✕</button>
      <div class="kicker">How to Play</div>
      <h2>遊び方</h2>

      <h4>場と基底</h4>
      <p>各プレイヤーは自分の「場」を持ち、最初は ${tex('1,\\; x,\\; x^{2}')} の 3 つの基底から始まる（3 次元）。
      場に書かれた関数 1 つが 1 つの基底であり、その個数が次元である。</p>

      <h4>基底が消えるとき</h4>
      <ul>
        <li>演算の結果、値が <b>0</b> になったとき</li>
        <li>演算の結果、<b>発散</b>したとき</li>
        <li>同じ場の他の基底と <b>線形従属</b>になったとき（片方を除去する）</li>
      </ul>

      <h4>手番にできること</h4>
      <p>1 手番につき「基底の追加」か「演算」のどちらか一方だけを行う。</p>
      <ul>
        <li><b>基底の追加</b> — 手札の関数カードを 1 枚、自分または相手の場に加える。</li>
        <li><b>演算</b> — 手札の演算子カードを場の基底に作用させる。</li>
      </ul>

      <h4>演算子</h4>
      <div class="opgrid">
        ${[
          ['\\nabla', '場の全基底を x で 1 回微分'],
          ['\\triangle', '場の全基底を x で 2 回微分'],
          ['\\frac{d}{dx}', '基底 1 つを微分（重ねがけ可）'],
          ['\\int', '基底 1 つを積分（重ねがけ可）'],
          ['\\times', '基底に手札の関数を乗じる'],
          ['\\div', '基底を手札の関数で割る'],
          ['\\lim_{x\\to+\\infty}', 'x → +∞ の極限'],
          ['\\lim_{x\\to-\\infty}', 'x → −∞ の極限'],
          ['\\lim_{x\\to 0}', 'x → 0 の極限'],
          ['\\limsup', 'x → +∞ の上限'],
          ['\\liminf', 'x → +∞ の下限'],
          ['\\sqrt{\\phantom{x}}', '基底の平方根'],
          ['f^{-1}', '基底の逆関数（y=f(x) を x について解く。n乗根・対数・一次分数式まで初等的に解ける形なら式で返す）'],
          ['\\log', '基底の対数'],
        ].map(([m, d]) => `<div class="oprow"><span class="m">${tex(m)}</span><span class="d">${d}</span></div>`).join('')}
      </div>

      <h4>本作での補足</h4>
      <ul>
        <li>線形従属が生じたときは、重複した側の基底を自動的に除去します（どちらを残すかは選べません）。</li>
        <li>カードの枚数は PDF に記載がないため、本作独自の構成（全 61 枚）です。</li>
        <li>手札は毎手 7 枚まで補充され、使った枚数だけ山札から引きます。</li>
        <li>数式は常にこれ以上簡単にできない形に整理されて表示されます（約分・同類項・指数の統合・分数の一本化）。</li>
      </ul>

      <h4>勝敗</h4>
      <p>相手の場を 0 次元にした者が勝ち。山札が尽きた時点で決着がついていなければ、次元の大きい者の勝ち。
      反則行為（実数で定義できない演算・定義域外へ近づく極限・振動する極限）を行った者はその場で敗北する。</p>

      <h4>関数カード</h4>
      <p style="font-size:16px;display:flex;gap:18px;flex-wrap:wrap;align-items:center">
        ${['f1', 'fx', 'fx2', 'fex', 'fsin', 'fcos', 'f0'].map((id) => tex(ALL_CARDS[id].latex)).join('&nbsp;&nbsp;·&nbsp;&nbsp;')}
      </p>

      <div class="foot">
        <span class="credit">原作「ナブラ演算子ゲーム」 / how_to_play.pdf より</span>
        <button class="btn" data-close="1">閉じる</button>
      </div>
    </div>
  </div>`;
}

function aboutModal() {
  return `
  <div class="modal-wrap" data-close="1">
    <div class="modal" data-stop="1">
      <button class="icon-btn close-x" data-close="1">✕</button>
      <div class="kicker">About</div>
      <h2>このゲームについて</h2>
      <p>「ナブラ演算子ゲーム」は、関数を基底とするベクトル空間の次元を、微分・積分・極限で削り合うカードゲームです。
      本作はそのルールをブラウザ上で遊べるようにした非公式のデジタル版で、計算はすべて記号計算エンジンが行います。</p>
      <h4>計算について</h4>
      <p>微分・積分・極限・線形従属の判定は、簡約された抽象構文木と数値的な極限判定によって行われます。
      積分できない関数（初等関数で表せないもの）や、振動する極限は「反則」として扱われます。</p>
      <h4>難易度</h4>
      <ul>
        <li><b>入門</b> — 一手の結果を読まず、直感で選ぶ。</li>
        <li><b>標準</b> — 一手の次元差を評価して選ぶ。</li>
        <li><b>上級</b> — こちらの最善応手まで読んで打つ。</li>
      </ul>
      <div class="foot">
        <span class="credit">Unofficial digital adaptation</span>
        <button class="btn" data-close="1">閉じる</button>
      </div>
    </div>
  </div>`;
}

function resultModal() {
  const g = S.gameOver;
  const win = g.winner === 'player';
  const draw = g.winner === 'draw';
  const diff = DIFFICULTIES.find((d) => d.id === S.difficulty);
  const heading = draw ? '引き分け' : win ? 'あなたの勝ち' : 'CPU の勝ち';
  const sub = g.how === 'foul'
    ? (win ? 'CPU が反則を犯した' : '反則行為による敗北')
    : g.how === 'deck'
      ? '山札切れ — 次元による判定'
      : '相手を 0 次元に追い込んだ';
  const verdict = draw
    ? '両者の次元は等しく、勝負はつかなかった。'
    : win
      ? '計算の責任を、相手に負わせた。'
      : '一手の計算が、勝敗を分けた。';
  return `
  <div class="modal-wrap">
    <div class="modal" style="width:min(560px,100%)">
      <div class="kicker">Final Position — ${diff.name}</div>
      <div class="result">
        <div class="big ${win ? 'win' : ''}">${heading}</div>
        <div class="sub">${sub}</div>
        <div class="verdict">${verdict}</div>
        ${g.reason ? `<p style="color:var(--seal);margin-top:8px;font-size:11.5px">${g.reason}</p>` : ''}
        <div class="stats">
          <div>あなた<b>${tex(`\\dim V = ${g.playerDim}`)}</b></div>
          <div>CPU<b>${tex(`\\dim V = ${g.cpuDim}`)}</b></div>
          <div>手数<b>${g.turns}</b></div>
        </div>
        <div class="actions">
          <button class="btn" data-act="again">もう一度</button>
          <button class="btn quiet" data-act="title">タイトルへ</button>
        </div>
      </div>
    </div>
  </div>`;
}

/* ============================ イベント ============================ */
function bind() {
  const app = document.getElementById('app');
  app.querySelectorAll('[data-diff]').forEach((el) => {
    el.addEventListener('click', () => newGame(el.dataset.diff));
    el.addEventListener('mouseenter', () => {
      const note = document.getElementById('diff-note');
      if (note) note.textContent = el.dataset.desc;
    });
    el.addEventListener('focus', () => {
      const note = document.getElementById('diff-note');
      if (note) note.textContent = el.dataset.desc;
    });
  });
  app.querySelectorAll('[data-open]').forEach((el) => {
    el.addEventListener('click', () => { S.modal = el.dataset.open; render(); });
  });
  app.querySelectorAll('[data-card]').forEach((el) => {
    el.addEventListener('click', () => {
      if (el.classList.contains('disabled')) return;
      const uid = el.dataset.card;
      const card = S.hands.player.find((c) => c.uid === uid);
      if (card) selectCard(card);
    });
  });
  app.querySelectorAll('[data-basis]').forEach((el) => {
    el.addEventListener('click', () => {
      const side = el.dataset.basis;
      const index = Number(el.dataset.index);
      const p = S.pending;
      if (!p) return;
      if (NEEDS_SIDE.includes(p.op)) { p.target = { side, index: 0 }; render(); return; }
      if ((p.op === 'mul' || p.op === 'div') && p.target) {
        p.target = { side, index };
        render();
        return;
      }
      if (NEEDS_BASIS.includes(p.op)) pickTarget(side, index);
    });
  });
  app.querySelectorAll('[data-side]').forEach((el) => {
    el.addEventListener('click', () => {
      if (!S.pending) return;
      S.pending.target = { side: el.dataset.side, index: 0 };
      render();
    });
  });
  app.querySelectorAll('[data-act]').forEach((el) => {
    el.addEventListener('click', () => {
      const a = el.dataset.act;
      if (a === 'cancel') cancelPending();
      else if (a === 'execute') executeMove();
      else if (a === 'discard') discardOne();
      else if (a === 'quit') { S.screen = 'title'; S.gameOver = null; S.pending = null; S.modal = null; render(); }
      else if (a === 'confirm-foul') {
        const c = S.confirm;
        S.confirm = null;
        if (!c) return;
        S.busy = true;
        S.pending = null;
        render();
        const ok = commit('player', c.move);
        if (!ok) return;
        if (S.gameOver) return;
        setTimeout(() => { if (!S.gameOver) nextTurn(); }, 380);
      }
      else if (a === 'result') { S.modal = 'result'; render(); }
      else if (a === 'again') { S.modal = null; newGame(S.difficulty); }
      else if (a === 'title') { S.modal = null; S.screen = 'title'; S.gameOver = null; render(); }
      else if (a === 'plus' && S.pending) {
        const avail = S.hands.player.filter((c) => c.typeId === S.pending.op).length;
        if (S.pending.count < avail) {
          S.pending.count++;
          const extra = S.hands.player.filter((c) => c.typeId === S.pending.op)[S.pending.count - 1];
          if (extra) S.pending.cardUids.push(extra.uid);
          render();
        }
      } else if (a === 'minus' && S.pending) {
        if (S.pending.count > 1) {
          S.pending.count--;
          S.pending.cardUids.pop();
          render();
        }
      }
    });
  });
}

function bindModal() {
  document.querySelectorAll('[data-confirm-close]').forEach((el) => {
    el.addEventListener('click', () => { S.confirm = null; render(); });
  });
  document.querySelectorAll('[data-close]').forEach((el) => {
    el.addEventListener('click', (e) => {
      if (el.dataset.stop) return;
      S.modal = null;
      render();
    });
  });
  document.querySelectorAll('.modal').forEach((el) => {
    el.addEventListener('click', (e) => e.stopPropagation());
  });
}

/* ============================ 起動 ============================ */
render();
