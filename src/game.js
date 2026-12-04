import nerdamer from 'nerdamer/all.js';

export const cards = {
  '1': {tex:'1', kind:'function'}, x:{tex:'x',kind:'function'}, 'x^2':{tex:'x^2',kind:'function'}, 'sin(x)':{tex:'\\sin x',kind:'function'}, 'cos(x)':{tex:'\\cos x',kind:'function'}, 'e^x':{tex:'e^x',kind:'function'}, '0':{tex:'0',kind:'function'},
  nabla:{tex:'\\nabla',kind:'all'}, delta:{tex:'\\Delta',kind:'all'}, diff:{tex:'\\frac{d}{dx}',kind:'chain'}, integral:{tex:'\\int',kind:'chain'}, mul:{tex:'\\times',kind:'binary'}, div:{tex:'\\div',kind:'binary'}, limP:{tex:'\\lim_{x\\to +\\infty}',kind:'single'}, limN:{tex:'\\lim_{x\\to -\\infty}',kind:'single'}, lim0:{tex:'\\lim_{x\\to 0}',kind:'single'}, sup:{tex:'\\limsup_{x\\to +\\infty}',kind:'single'}, inf:{tex:'\\liminf_{x\\to +\\infty}',kind:'single'}, sqrt:{tex:'\\sqrt{\\phantom{x}}',kind:'single'}, inverse:{tex:'f^{-1}',kind:'single'}, log:{tex:'\\log',kind:'single'}
};
const deck=['1','x','x^2','sin(x)','cos(x)','e^x','0','nabla','delta','diff','diff','integral','mul','div','limP','limN','lim0','sup','inf','sqrt','inverse','log'];
export const draw=()=>deck[Math.floor(Math.random()*deck.length)];
export const hand=()=>Array.from({length:7},draw);
export const initial=()=>({fields:[['1','x','x^2'],['1','x','x^2']], hands:[hand(),hand()], turn:0, winner:null, message:'カードを選んで、場に作用させましょう。', history:[]});
export function tex(expr){try{return nerdamer(expr).toTeX()}catch{return expr}}
function simplify(expr){const r=nerdamer(expr).toString(); if (/NaN|undefined|imaginary|\bi\b|integrate\(|diff\(|limit\(/.test(r)) throw Error('この演算は計算できません'); return r;}
function normalize(field){const out=[]; for(const expr of field){const v=simplify(expr); if(v==='0'||/Infinity/.test(v))continue; if(out.some(other=>{try{return !nerdamer(`(${v})/(${other})`).variables().includes('x')}catch{return false}}))continue; out.push(v)} return out;}
function operation(expr, card, operand){
 switch(card){
 case 'nabla': case 'diff': return simplify(`diff((${expr}),x)`);
 case 'delta': return simplify(`diff((${expr}),x,2)`);
 case 'integral': return simplify(`integrate((${expr}),x)`);
 case 'mul': return simplify(`(${expr})*(${operand})`);
 case 'div': if(operand==='0')throw Error('0で割ることはできません'); return simplify(`(${expr})/(${operand})`);
 case 'sqrt': if(expr==='0'||expr==='1'||expr==='e^x'||expr==='x^2') return simplify(`sqrt(${expr})`); throw Error('実数全体で定義できない平方根です');
 case 'log': if(expr==='1'||expr==='e^x')return simplify(`log(${expr})`); throw Error('実数全体で定義できない対数です');
 case 'inverse': {const map={'x':'x','e^x':'log(x)','log(x)':'e^x'}; if(!map[expr])throw Error('この関数の逆関数は扱えません'); return map[expr]}
 case 'limP': case 'limN': case 'lim0': case 'sup': case 'inf': {
   if ((card==='sup'||card==='inf') && (expr==='sin(x)'||expr==='cos(x)')) return card==='sup'?'1':'-1';
   if(card!=='lim0' && /sin\(x\)|cos\(x\)/.test(expr)) throw Error('振動する極限は選べません');
   const point=card==='lim0'?'0':card==='limN'?'-Infinity':'Infinity';
   const r=simplify(`limit((${expr}),x,${point})`); if(/NaN|undefined|limit\(/.test(r))throw Error('この極限は計算できません'); return r;
 }
 default: throw Error('演算を選択してください');
 }
}
export function apply(state, player, fieldIndex, target, indices){
 if(state.winner!==null||state.turn!==player)throw Error('今は操作できません');
 if(!indices.length)throw Error('カードを選んでください');
 const selected=indices.map(i=>state.hands[player][i]); if(selected.some(x=>!x))throw Error('カードがありません');
 const first=selected[0], kind=cards[first].kind;
 let fields=state.fields.map(f=>[...f]);
 if(kind==='function') {if(selected.length!==1)throw Error('関数は1枚だけ追加できます'); fields[fieldIndex]=normalize([...fields[fieldIndex],first]);}
 else {
  if(!fields[fieldIndex].length)throw Error('対象の基底がありません');
  if(kind==='all'){if(selected.length!==1)throw Error('この演算は1枚だけ使えます'); fields[fieldIndex]=normalize(fields[fieldIndex].map(e=>operation(e,first)));}
  else {
   if(target===null||!fields[fieldIndex][target])throw Error('対象の基底を選んでください');
   let value=fields[fieldIndex][target];
   if(kind==='chain'){if(selected.some(c=>cards[c].kind!=='chain'))throw Error('微分・積分カードだけを続けて選んでください'); for(const c of selected)value=operation(value,c);}
   else if(kind==='binary'){if(selected.length<2||selected.length%2!==0)throw Error('演算子と関数を交互に選んでください'); for(let i=0;i<selected.length;i+=2){if(cards[selected[i]].kind!=='binary'||cards[selected[i+1]].kind!=='function')throw Error('演算子と関数を交互に選んでください'); value=operation(value,selected[i],selected[i+1]);}}
   else {if(selected.length!==1)throw Error('この演算は1枚だけ使えます');value=operation(value,first);}
   fields[fieldIndex][target]=value; fields[fieldIndex]=normalize(fields[fieldIndex]);
  }
 }
 const hands=state.hands.map(h=>[...h]); for(const i of [...indices].sort((a,b)=>b-a))hands[player].splice(i,1); while(hands[player].length<7)hands[player].push(draw());
 const winner=fields[1-player].length===0?player:fields[player].length===0?1-player:null;
 const action=`${player===0?'あなた':'CPU'}：${selected.map(c=>cards[c].tex.replaceAll('\\','')).join(' → ')} を${fieldIndex===0?'あなた':'CPU'}の場に使用`;
 return {...state,fields,hands,turn:1-player,winner,message:action,history:[action,...state.history].slice(0,8)};
}
export function cpuMove(state,difficulty){
 const choices=[]; for(let i=0;i<state.hands[1].length;i++){const c=state.hands[1][i], kind=cards[c].kind; const combos=kind==='binary'?state.hands[1].map((x,j)=>cards[x].kind==='function'&&i!==j?[i,j]:null).filter(Boolean):[[i]];
 for(const indices of combos)for(const f of [0,1])for(const t of (kind==='all'||kind==='function'?[null]:state.fields[f].map((_,j)=>j))){try{const next=apply(state,1,f,t,indices); const score=(state.fields[0].length-next.fields[0].length)*4+(next.fields[1].length-state.fields[1].length)*3+(next.winner===1?100:0)-(next.winner===0?100:0); choices.push({next,score})}catch{}}}
 if(!choices.length)return {...state,turn:0,message:'CPUは使えるカードがなく、手札を交換しました。',hands:[state.hands[0],hand()]};
 choices.sort((a,b)=>b.score-a.score); const pool=difficulty==='easy'?choices:difficulty==='normal'?choices.slice(0,Math.max(1,Math.ceil(choices.length/3))):choices.filter(c=>c.score===choices[0].score); return pool[Math.floor(Math.random()*pool.length)].next;
}
