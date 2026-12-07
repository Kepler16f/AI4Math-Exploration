
const dirs=[1,-1,64,-64],width=64,center=32*64+32;
const sorts=a=>a.sort((a,b)=>a-b);
function orients(A){
 let result=[],seen=new Set();
 for(let code=0;code<8;code++){
  let u=[],v=[],m1=Infinity,m2=Infinity;
  for(let z of A){let x=(z&63),y=z>>6;
   if(code&1)[x,y]=[y,x];if(code&2)x=-x;if(code&4)y=-y;
   m1=Math.min(m1,x);m2=Math.min(m2,y);u.push(x);v.push(y);
  }
  let q=sorts(u.map((x,i)=>x-m1+64*(v[i]-m2))), sk=String.fromCharCode(...q);
  if(!seen.has(sk)){seen.add(sk);result.push(q)}
 }
 return result;
}
function canon(A){
 let best;
 for(let Q of orients(A)){let sk=String.fromCharCode(...Q);if(best===undefined||sk<best)best=sk;}
 return best;
}
function cells(S){return [...S].map(x=>x.charCodeAt(0))}
function at(A){
 let ax=Math.min(...A.map(x=>x&63)),ay=Math.min(...A.map(x=>x>>6));
 return A.map(x=>x-ax-64*ay);
}
function connected(A){
 let seen=new Set([A[0]]), map=new Set(A), Q=[A[0]];
 for(let j=0;j<Q.length;j++)for(let d of dirs){let n=Q[j]+d;if(map.has(n)&&!seen.has(n)){seen.add(n);Q.push(n);}}
 return Q.length===A.length;
}
const all=[[],['\0']];
for(let n=2;n<=6;n++){let s=new Set();for(let p of all[n-1]){let A=cells(p).map(x=>x+center), se=new Set(A);
 for(let x of A)for(let d of dirs)if(!se.has(x+d))s.add(canon([...A,x+d]));
}all[n]=[...s].sort()}
const hex=all[6].map((p,id)=>{let A=cells(p).map(x=>x+center), dels=[...new Set(A.map((_,i)=>A.filter((_,j)=>i!==j)).filter(connected).map(canon))].sort((a,b)=>orients(cells(a)).length-orients(cells(b)).length||a.localeCompare(b));return {p,id,A:cells(p),dels,ori:orients(cells(p))}});
const groups=new Map();
for(let P of hex){let d=P.dels[0];if(!groups.has(d))groups.set(d,[]);groups.get(d).push(P)}
const str=A=>A.map(z=>[z&63,z>>6]);const pict=A=>{
 let a=new Set(A),w=Math.max(...A.map(v=>v&63))+1,h=Math.max(...A.map(v=>v>>6))+1;
 return Array.from({length:h},(_,i)=>Array.from({length:w},(_,j)=>a.has(i*64+j)?'#':'.').join('')).join('/');
};
console.log(JSON.stringify({stage:'setup',counts:all.map(s=>s.length),groups:[...groups].map(([s,P])=>({S:pict(cells(s)),ids:P.map(z=>[z.id,pict(z.A)])}))}));

const selected=((process.argv[1]?.endsWith('.js') ? process.argv[2] : process.argv[1])??'all').split(','), cap=Number(process.env.F17_CAP??Infinity), limit=Number(process.env.F17_LIMIT??17);
const stride=limit-14, minArea=Number(process.env.F17_MIN??15);
const occ=new Uint8Array(4096), marks=new Int32Array(4096), idx=new Uint8Array(4096),mpos=new Int32Array(8*4096);
let clock=1;
function boundary(A){
 let L=[],mark=++clock;
 for(let x of A)for(let d of dirs){let z=x+d;if(!occ[z]&&marks[z]!==mark){marks[z]=mark;L.push(z);}}
 return L;
}
function maskgroup(A,ori){
 let subs=[],seen=new Set();
 for(let O of ori)for(let x of A){
  let b=x-O[0], M=0, i=0;
  for(;i<O.length;i++){let z=b+O[i],k=idx[z];if(!k)break;M|=1<<(k-1)}
  if(i===O.length&&!seen.has(M)){seen.add(M);subs.push(M);}
 }
 return subs;
}
function twice(li){for(let i=0;i<li.length;i++)for(let j=0;j<i;j++)if((li[i]&li[j])===0)return true;return false}
function thrice(li){for(let i=0;i<li.length;i++)for(let j=0;j<i;j++)if((li[i]&li[j])===0){const u=li[i]|li[j];for(let k=0;k<j;k++)if((u&li[k])===0)return true}return false}
const allO=new Map();for(let T of all)for(let q of T)allO.set(q,orients(cells(q)));
function check(A, P){
 for(let D of P.dels)if(!thrice(maskgroup(A,allO.get(D))))return false;
 let adj=A.map(x=>dirs.reduce((m,d)=>idx[x+d]?m|1<<(idx[x+d]-1):m,0)), layers=new Set(A.map((_,i)=>1<<i));
 let dots=M=>{let a=[];while(M){let k=M&-M;M^=k;a.push(A[31-Math.clz32(k)]);}return a};
 for(let n=1;n<=Math.floor(A.length/2);n++){
   let group=new Map();
   for(let m of layers){
    if(n===6){let prev=group.get(canon(dots(m)));if(!prev)group.set(canon(dots(m)),[m]);else prev.push(m);}
    else{let c=canon(dots(m));if(!group.has(c))group.set(c,[]);group.get(c).push(m);}
   }
   for(let [c,L] of group){if(c===P.p)continue;if(twice(L)&&!thrice(L))return false}
   let next=new Set();
   if(n<Math.floor(A.length/2))for(let m of layers){let nb=0,r=m;while(r){let k=r&-r;r^=k;nb|=adj[31-Math.clz32(k)];}nb&=~m;while(nb){let k=nb&-nb;nb^=k;next.add(m|k);}}
   layers=next;
 }
 return true;
}
let start=Date.now(),gnum=0;
for(let [S,Ps] of groups){
 let label=gnum++;if(!selected.includes('all')&&!selected.includes(String(label)))continue;
 if(process.env.F17_TARGETS)Ps=Ps.filter(P=>process.env.F17_TARGETS.split(',').includes(String(P.id)));
 if(!Ps.length)continue;
 const root=cells(S).map(x=>x+center),O=allO.get(S), seen=Array.from({length:4*stride},()=>new Set());
 const stats={label,shape:pict(cells(S)),states:Array(4*stride).fill(0),frames:Array(stride).fill(0),targets:Ps.map(p=>({id:p.id,shape:pict(p.A),matched:0,valid:0,min:100,frame:null})),aborted:false};
 let tick=0;
 function dfs(A,k,l){
   let s=String.fromCharCode(...A),j=k*stride+l;
   if(seen[j].has(s))return;
   seen[j].add(s);stats.states[j]++;
   if(++tick>cap){stats.aborted=true;return;}
   if((tick%1000000)===0)console.log(JSON.stringify({stage:'progress',label,tick,ms:Date.now()-start,stats}));
   if(k===3){
     stats.frames[l]++;
     if(A.length>=minArea){
     for(let i=0;i<A.length;i++)idx[A[i]]=i+1;
     for(let i=0;i<Ps.length;i++){
        let p=Ps[i],st=stats.targets[i];
        if(st.min<=A.length)continue;
        let PP=maskgroup(A,p.ori);if(!twice(PP)||thrice(PP))continue;
        st.matched++;
        if(check(A,p)){
          st.valid++;st.min=A.length;st.frame=pict(cells(canon(A)));
          console.log(JSON.stringify({stage:'hit',label,id:p.id,shape:pict(p.A),n:A.length,frame:st.frame,ms:Date.now()-start}));
        }
     }
     for(let x of A)idx[x]=0;
     }
   }
   if(k*5+l===limit||stats.targets.every(t=>t.min<=minArea))return;
   let B=boundary(A);
   if(k<3){
    let stamp=++clock, list=[];
    for(let o=0;o<O.length;o++)for(let x of B)for(let t of O[o]){
      let anchor=x-t, key=(o<<12)+anchor;
      if(mpos[key]===stamp)continue;
      mpos[key]=stamp;
      if(O[o].every(t=>!occ[anchor+t])){
       list.push([o,anchor]);
      }
    }
    for(let [o,b] of list){
      let X=O[o].map(x=>x+b);
      for(let x of X)occ[x]=1;
      dfs(sorts([...A,...X]),k+1,l);
      for(let x of X)occ[x]=0;
      if(stats.aborted)return;
    }
   }
   if(l<limit-15)for(let x of B){
     occ[x]=1;dfs(sorts([...A,x]),k,l+1);occ[x]=0;
     if(stats.aborted)return;
   }
 }
 for(let x of root)occ[x]=1;
 dfs(root,1,0);
 for(let x of root)occ[x]=0;
 console.log(JSON.stringify({stage:'done',...stats,ms:Date.now()-start}));
}


