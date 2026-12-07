#!/usr/bin/env node
'use strict';
/* Exhaustive area-15/16 classification for Friedman's distinguishing frames.
The contact graph of the triple (or triple + singleton) is connected, so a
connected contact ordering exists beginning at the chosen first pentomino.
All rotations/reflections/translations are tested before canonicalizing. */

const B=64,D=[1,-1,64,-64];
function XY(z){let x=Math.floor((z+32)/64);return [x,z-64*x]}
function norm(S){let minx=40,miny=40;for(let z of S){ let [x,y]=XY(z);minx=Math.min(x,minx);miny=Math.min(y,miny);} let del=64*minx+miny;return S.map(z=>z-del).sort((a,b)=>a-b);}
function tr(S){let out=new Map();for(let i=0;i<8;i++){const T=norm(S.map(z=>{let [x,y]=XY(z);if(i&4)[x,y]=[y,x];return ((i&1)?-x:x)*64+((i&2)?-y:y)}));out.set(T.join(','),T)}return out;}
function canon(S){let out=null;for(let k of tr(S).keys())if(out===null||k<out)out=k;return out;}
function unpack(k){return k.split(',').map(Number);}
function adjacent(S){let out=new Set(S.flatMap(s=>D.map(d=>s+d)));for(let z of S)out.delete(z);return out;}
function isconn(S){const U=new Set(S),V=new Set(),Q=[S[0]];V.add(S[0]); for(let i=0;i<Q.length;i++){for(let d of D){let n=Q[i]+d;if(U.has(n)&&!V.has(n)){V.add(n);Q.push(n);}}}return V.size===S.length;}
function shapes(N){let S=['0'];const out=[[],S];for(let n=2;n<=N;n++){let T=new Set();for(let p of S){const s=unpack(p);for(let z of adjacent(s))T.add(canon([...s,z]));}S=[...T].sort();out.push(S);}return out;}
function addTile(S,T,byOri){const U=new Set(S),R=new Map();for(const z of adjacent(S))for(const A of byOri)for(const anchor of A){const t=z-anchor,X=A.map(a=>a+t);if(X.every(a=>!U.has(a)))R.set(X.join(','),X);}return [...R.values()];}
function tile3(T){const O=[...tr(T).values()];const Fs=new Set();let J=new Set();for(const second of addTile(T,T,O)){const S=norm(T.concat(second));J.add(canon(S));}
for(const key of J){const S=unpack(key);for(const A of addTile(S,T,O))Fs.add(canon(S.concat(A)));} return [Fs,J.size];}

function masksOf(S,T){const O=[...tr(T).values()],U=new Map(S.map((z,i)=>[z,i])),M=new Set();
for(const A of O)for(const z of S){const del=z-A[0]; let m=0;
for(const a of A){const i=U.get(a+del);if(i===undefined){m=0;break;}m|=1<<i;}if(m)M.add(m);}
return [...M];}
function pair(M){for(let i=0;i<M.length;i++)for(let j=i+1;j<M.length;j++)if(!(M[i]&M[j]))return true;return false;}

function family(T, n) {
 if(n===15) return tile3(T)[0];
 if(n!==16) throw Error("Only area 15 or 16");
 const P=[...tr(T).values()],U=[[0]];
 const sets = new Map([["1,0",new Set([canon(T)])]]);
 for(let used=1;used<=3;used++)for(let lone=0;lone<=1;lone++){
   let Q=sets.get(used+','+lone);
   if(!Q)continue;
   for(let type of ['pent','unit']){
     if(type==='pent'?used===3:lone===1)continue;
     const dst=(used+(type==='pent'?1:0))+','+(lone+(type==='unit'?1:0));
     if(!sets.has(dst))sets.set(dst,new Set());
     const V=sets.get(dst), O=type==='pent'?P:U;
     for(const F of Q){let S=unpack(F); for(const A of addTile(S,null,O))V.add(canon(S.concat(A)));}
   }
 }
 return sets.get('3,1');
}
function pack2bad(F,key,sh){
 for(let n=2;n<=Math.floor(F.length/2);n++)for(const t of sh[n]){
  if(t===key)continue;
  const M=masksOf(F,unpack(t));if(!pair(M))continue;
  if(F.length<3*n)return [n,t];
  let triple=false;
  full: for(let i=0;i<M.length;i++)for(let j=i+1;j<M.length;j++){
   if(M[i]&M[j])continue;
   const m=M[i]|M[j];
   for(let k=j+1;k<M.length;k++)if(!(m&M[k])){triple=true;break full;}
  }
  if(!triple)return [n,t];
 }
 return null;
}
function run(area, omit=[]){
 const S=shapes(Math.floor(area/2));
 const families=S[5].map(x=>family(unpack(x),area));
 const out={area,description:"Free edge-connected frames. Coordinates are row and column; normalized and canonical under D4.",pentominoes:S[5].map(k=>unpack(k).map(XY)),pentFamilies:families.map(F=>F.size),hexominoes:[]};
 for(let i=0;i<S[6].length;i++){
  if(omit.includes(i))continue;
  const key=S[6][i],T=unpack(key);
  const deletions=[...new Set(T.map((_,j)=>T.filter((_,k)=>k!==j)).filter(isconn).map(P=>S[5].indexOf(canon(P))))].sort((a,b)=>a-b);
  if(deletions.some(j=>j<0)||!deletions.length)throw Error("Bad pentomino deletion");
  const bySize=deletions.slice().sort((a,b)=>families[a].size-families[b].size);
  const eligible=[...families[bySize[0]]].filter(F=>bySize.every(k=>families[k].has(F))).sort();
  const copies=eligible.filter(F=>pair(masksOf(unpack(F),T)));
  const bad={},valid=[];
  for(const F of copies){
   const next=pack2bad(unpack(F),key,S);
   if(next===null)valid.push(unpack(F).map(XY));
   else {let [n,t]=next;let k=n+':'+S[n].indexOf(t);bad[k]=(bad[k]||0)+1;}
  }
  out.hexominoes.push({id:i,target:T.map(XY),deletions,eligible:eligible.length,twoCopies:copies.length,competitors:bad,witnessCount:valid.length,witnesses:valid});
 }
 return out;
}
const area=Number(process.argv[2]||15);
const skip=process.argv.slice(3).map(Number);
process.stdout.write(JSON.stringify(run(area,skip),null,2)+'\n');

