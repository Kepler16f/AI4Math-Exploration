#!/usr/bin/env node
"use strict";
const fs=require("fs"),path=require("path");
const src=fs.readFileSync(path.join(__dirname,"f17v2_algebra_area21_mult2.js"),"utf8").replace(/^#![^\n]*\n/,"").split("const n=Number(process.argv")[0];
const {shapes,unpack,canon,isconn,masksOf,XY}=eval(src+"({shapes,unpack,canon,isconn,masksOf,XY})");
const target=[[0,0],[0,1],[1,0],[1,1],[1,2],[2,1]];
const frame=[[0,0],[0,1],[1,0],[1,1],[1,2],[2,1],[2,2],[2,3],[3,2],[3,3],[3,4],[3,5],[4,3],[4,4],[4,5],[4,6],[5,5],[5,6],[6,5],[6,6],[6,7],[7,6]];
const P=canon(target.map(([x,y])=>64*x+y)),F=frame.map(([x,y])=>64*x+y);
if(F.length!==22||new Set(F).size!==22||!isconn(F))throw Error("Bad frame");
function hasK(M,k,W=0,j=0){
 if(k===0)return true;
 for(let i=j;i<=M.length-k;i++)if(!(M[i]&W)&&hasK(M,k-1,W|M[i],i+1))return true;
 return false;
}
const S=shapes(7), hist=[];
for(let n=1;n<=7;n++){
 const h={};
 for(let k of S[n]){
  const M=masksOf(F,unpack(k));let u=0;
  for(let i=Math.floor(F.length/n);i>0;i--)if(hasK(M,i)){u=i;break;}
  if((u===3)!==(k===P))throw Error("Not unique at three");
  h[u]=(h[u]||0)+1;
 }
 hist.push(h);
}
console.log(JSON.stringify({target,frame,pack:3,packingNumberHistogramBySize:hist},null,2));

