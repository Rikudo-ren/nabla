import { C, X, pow, derivative, integrate, isZeroFunc, findDependentPair, applyLimit, sqrtFoul, logFoul, makeInverse, funcCardToNode, mul, div, sqrtN, logN } from './math.js';

export function initialField() {
  return [C(1), X(), pow(X(), C(2))];
}

// 場を正規化: 0 になった基底と、後から生じた線形従属の一方を取り除く
export function normalize(field) {
  const removed = [];
  let f = [];
  for (const node of field) {
    if (isZeroFunc(node)) { removed.push({ node, reason: 'zero' }); continue; }
    f.push(node);
  }
  let pair;
  let guard = 0;
  while ((pair = findDependentPair(f)) && guard++ < 20) {
    const [i, j] = pair;
    // 先にあった基底を残し、後から現れた方を取り除く
    removed.push({ node: f[j], reason: 'dependent', with: f[i] });
    f.splice(j, 1);
  }
  return { field: f, removed };
}

// move → 結果。{ ok, foul, reason, fields, events }
export function applyMove(fields, move) {
  const pf = [...fields.playerField];
  const cf = [...fields.cpuField];
  const foul = (reason) => ({ ok: false, foul: true, reason, fields: { playerField: pf, cpuField: cf }, events: [] });
  const events = [];
  const fieldOf = (side) => (side === 'player' ? pf : cf);
  const setField = (side, v) => { if (side === 'player') pf.splice(0, pf.length, ...v); else cf.splice(0, cf.length, ...v); };

  const finish = (side, next) => {
    const { field, removed } = normalize(next);
    setField(side, field);
    for (const r of removed) events.push({ type: 'removed', ...r });
    return { ok: true, foul: false, fields: { playerField: pf, cpuField: cf }, events };
  };

  switch (move.kind) {
    case 'add': {
      const node = funcCardToNode(move.funcType);
      const side = move.target ? move.target.side : 'player';
      if (isZeroFunc(node)) {
        events.push({ type: 'removed', node, reason: 'zero' });
        return { ok: true, foul: false, fields: { playerField: pf, cpuField: cf }, events };
      }
      return finish(side, [...fieldOf(side), node]);
    }
    case 'nabla':
    case 'delta': {
      const side = move.target ? move.target.side : 'player';
      const trans = (f) => (move.kind === 'nabla' ? derivative(f) : derivative(derivative(f)));
      return finish(side, fieldOf(side).map(trans));
    }
    case 'ddx':
    case 'int': {
      const { side, index } = move.target;
      const field = fieldOf(side);
      if (!field[index]) return foul('対象の基底が存在しません');
      let f = field[index];
      const times = move.count || 1;
      for (let i = 0; i < times; i++) {
        if (move.kind === 'ddx') f = derivative(f);
        else {
          const r = integrate(f);
          if (r === null) return foul('この基底は初等関数では積分できません');
          f = r;
        }
      }
      events.push({ type: 'transformed', before: field[index], after: f });
      const next = [...field];
      next[index] = f;
      return finish(side, next);
    }
    case 'mul':
    case 'div': {
      const { side, index } = move.target;
      const field = fieldOf(side);
      if (!field[index]) return foul('対象の基底が存在しません');
      let f = field[index];
      const before = f;
      for (const ft of move.funcTypes) {
        const g = funcCardToNode(ft);
        if (move.kind === 'div' && isZeroFunc(g)) return foul('0 で割ることはできません');
        f = move.kind === 'mul' ? mul(f, g) : div(f, g);
      }
      events.push({ type: 'transformed', before, after: f });
      const next = [...field];
      next[index] = f;
      return finish(side, next);
    }
    case 'lim': {
      const { side, index } = move.target;
      const field = fieldOf(side);
      if (!field[index]) return foul('対象の基底が存在しません');
      const r = applyLimit(field[index], move.limitKind);
      if (r.kind === 'foul') return foul(r.reason);
      if (r.kind === 'diverge') {
        events.push({ type: 'diverged', before: field[index] });
        const next = [...field];
        next.splice(index, 1);
        setField(side, next);
        return { ok: true, foul: false, fields: { playerField: pf, cpuField: cf }, events };
      }
      events.push({ type: 'transformed', before: field[index], after: r.node });
      const next = [...field];
      next[index] = r.node;
      return finish(side, next);
    }
    case 'sqrt':
    case 'log':
    case 'inv': {
      const { side, index } = move.target;
      const field = fieldOf(side);
      if (!field[index]) return foul('対象の基底が存在しません');
      const f = field[index];
      let node;
      if (move.kind === 'sqrt') {
        const chk = sqrtFoul(f);
        if (chk.foul) return foul(chk.reason);
        node = sqrtN(f);
      } else if (move.kind === 'log') {
        const chk = logFoul(f);
        if (chk.foul) return foul(chk.reason);
        node = logN(f);
      } else {
        const r = makeInverse(f);
        if (r.kind === 'foul') return foul(r.reason);
        node = r.node;
      }
      events.push({ type: 'transformed', before: f, after: node });
      const next = [...field];
      next[index] = node;
      return finish(side, next);
    }
    case 'discard':
      return { ok: true, foul: false, fields: { playerField: pf, cpuField: cf }, events };
    default:
      return foul('解釈できない操作です');
  }
}

export { initialField as makeInitialField };
