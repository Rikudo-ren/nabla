import test from 'node:test'; import assert from 'node:assert/strict'; import {initial,apply,cpuMove} from './game.js';
function state(cards){const s=initial();s.hands[0]=cards;return s}
test('全体微分で定数を消す',()=>{const s=state(['nabla']);assert.deepEqual(apply(s,0,1,null,[0]).fields[1],['1','2*x'])});
test('線形従属の追加は残らない',()=>{const s=state(['x']);assert.deepEqual(apply(s,0,1,null,[0]).fields[1],['1','x','x^2'])});
test('連続微分と積分を順番に使う',()=>{const s=state(['diff','integral']);const r=apply(s,0,1,2,[0,1]);assert.deepEqual(r.fields[1],['1','x','x^2'])});
test('除算でゼロを拒否する',()=>{const s=state(['div','0']);assert.throws(()=>apply(s,0,1,0,[0,1]),/0で割る/)});
test('最後の基底を消せば勝利',()=>{const s=state(['diff']);s.fields[1]=['1'];assert.equal(apply(s,0,1,0,[0]).winner,0)});
test('CPUは有効な手を進める',()=>{const s=state(['x']);s.turn=1;s.hands[1]=['nabla'];const r=cpuMove(s,'hard');assert.equal(r.turn,0);assert.equal(r.fields[0].length,2)});
