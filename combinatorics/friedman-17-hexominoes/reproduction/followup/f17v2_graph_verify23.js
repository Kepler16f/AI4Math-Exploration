#!/usr/bin/env node
'use strict';
// Independent arithmetic verification of the 23-cell D-hexomino witness.
// Cells encoded by 64*row+column; all coordinates stay within signed column range.
const dirs=[1,-1,64,-64];
function rc(z){let r=Math.floor((z+32)/64);return [r,z-64*r]}
function orientations(S){
 const map=new Map;
 for(let k=0;k<8;k++){
  const a=S.map(z=>{let [x,y]=rc(z);if(k&1)[x,y]=[y,x];if(k&2)x=-x;if(k&4)y=-y;return[x,y]});
  const x0=Math.min(...a.map(z=>z[0])), y0=Math.min(...a.map(z=>z[1]));
  const b=a.map(([x,y])=>64*(x-x0)+y-y0).sort((a,b)=>a-b);
  map.set(b.join(','),b);
 }
 return map;
}
function canonical(S){return [...orientations(S).keys()].sort()[0]}
const F=['#....#.','#######','.######','....#.#','....##.','...###.','...#...'].flatMap((x,r)=>[...x].flatMap((v,c)=>v==='#'?[64*r+c]:[]));
const target=canonical([0,1,64,65,129,130]), pos=new Map(F.map((c,i)=>[c,i]));
function packings(Q){
 const L=new Set;
 for(const T of orientations(Q).values())for(const p of F){
  const a=T.map(z=>pos.get(z+p-T[0]));
  if(a.every(i=>i!==undefined))L.add(a.reduce((m,i)=>m|(1<<i),0));
 }return [...L];
}
function find(M,k,i=0,U=0){
 if(!k)return [];
 for(let j=i;j<=M.length-k;j++)if(!(M[j]&U)){
  let R=find(M,k-1,j+1,U|M[j]);if(R)return [M[j],...R];
 }
 return null;
}
let S=new Set(['0']), hits=[], hist=[];
for(let n=1;n<=7;n++){
 const counts=new Map;
 for(const q of S){
  const Q=q.split(',').map(Number), M=packings(Q);
  let k=Math.floor(F.length/n),w=null;
  for(;k>=1;k--){w=find(M,k);if(w)break;}
  counts.set(k,1+(counts.get(k)||0));
  if(k===3)hits.push([q,w.map(m=>F.filter((_,j)=>(m>>j)&1).map(rc))]);
 }
 hist.push(Object.fromEntries(counts));
 const T=new Set;
 if(n<7)for(const q of S){
  const Q=q.split(',').map(Number), Z=new Set(Q);
  for(const z of Q)for(const d of dirs)if(!Z.has(z+d))T.add(canonical([...Q,z+d]));
 }
 S=T;
}
if(hits.length!==1||hits[0][0]!==target)throw Error('not distinguishing');
console.log(JSON.stringify({target,frame:F.map(rc),hist,hits},null,2));
