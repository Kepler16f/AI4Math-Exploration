#!/usr/bin/env node
"use strict";
const fs=require("fs"),path=require("path");
const src=fs.readFileSync(path.join(__dirname,"f17v2_algebra_area21_mult2.js"),"utf8").replace(/^#![^\n]*\n/,"").split("const n=Number(process.argv")[0];
const {shapes,unpack,canon,isconn,masksOf,XY,pair,triple}=eval(src+"({shapes,unpack,canon,isconn,masksOf,XY,pair,triple})");
const target=[[0,0],[0,1],[1,0],[1,1],[1,2],[2,2]];
const frame=[[0,4],[0,5],[0,6],[1,3],[1,4],[2,1],[2,2],[2,3],[2,6],[3,0],[3,1],[3,2],[3,3],[3,4],[3,5],[3,6],[4,0],[4,1],[4,4],[4,5]];
const T=target.map(([x,y])=>64*x+y),P=canon(T),F=frame.map(([x,y])=>64*x+y);
if(F.length!==20||new Set(F).size!==20||!isconn(F))throw Error("Bad frame");
const S=shapes(10),ties=[],packingPair=[];
for(let n=2;n<=10;n++)for(let k of S[n]){
 const M=masksOf(F,unpack(k));
 if(!pair(M)||triple(M))continue;
 ties.push({n,isTarget:k===P,shape:unpack(k).map(XY)});
 if(k===P) loop:for(let i=0;i<M.length;i++)for(let j=i+1;j<M.length;j++)if(!(M[i]&M[j])){
  for(let h of [M[i],M[j]])packingPair.push(frame.filter((_,l)=>h&(1<<l)));
  break loop;
 }
}
if(ties.length!==1||!ties[0].isTarget)throw Error("D is not unique at two");
const label=new Map();
for(let i=0;i<frame.length;i++) label.set(F[i],"#");
for(let i=0;i<2;i++)for(let [x,y] of packingPair[i])label.set(64*x+y,i===0?"A":"B");
const diagram=Array.from({length:5},(_,x)=>Array.from({length:7},(_,y)=>label.get(64*x+y)||".").join(""));
console.log(JSON.stringify({area:20,target,frame,packingPair,diagram,ties},null,2));

