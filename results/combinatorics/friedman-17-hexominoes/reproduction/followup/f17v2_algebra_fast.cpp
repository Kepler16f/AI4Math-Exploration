
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;
using U=__uint128_t; using Q=uint32_t; using Cell=pair<int,int>;
using Set=unordered_set<U,struct Hash>;
struct Hash {
  size_t operator()(U x) const noexcept {
    uint64_t h=(uint64_t)x ^ ((uint64_t)(x>>64)*0x9e3779b97f4a7c15ull);
    h=(h^(h>>30))*0xbf58476d1ce4e5b9ull;
    h=(h^(h>>27))*0x94d049bb133111ebull;return h^(h>>31);
  }
};
const int L=27,O=3;using Grid=array<Q,L>;
using Cells=vector<Cell>; using Ori=vector<vector<int>>;
using Masks=vector<Q>;
static Q revs[2048];
U encRows(const Q *R,int h,int w) {
  U a=0,b=0,c=0,d=0;
  for(int i=0;i<h;i++){
    Q v=R[i],r=revs[v]>>(11-w);
    a|=U(v)<<(i*w); b|=U(r)<<(i*w);
    c=(c<<w)|v; d=(d<<w)|r;
  }
  return min(min(a,b),min(c,d));
}
U canon(const Grid &B) {
 int lo=L,hi=-1;Q span=0;
 for(int i=0;i<L;i++)if(B[i]){lo=min(i,lo);hi=i;span|=B[i];}
 int left=__builtin_ctz(span),right=31-__builtin_clz(span),h=hi-lo+1,w=right-left+1;
 Q cols[L]={},rows[L]={};
 U m=~U(0);
 if(w<=h){
  for(int i=0;i<h;i++)rows[i]=B[lo+i]>>left;
  m=encRows(rows,h,w);
 }
 if(h<=w){
  for(int i=0;i<h;i++)for(Q v=B[lo+i]>>left;v;v&=v-1)
   cols[__builtin_ctz(v)]|=Q(1)<<i;
  m=min(m,encRows(cols,w,h));
 }
 return (m<<4)|min(w,h);
}
Cells decode(U k) {
 int w=k&15;U a=k>>4;Cells s;
 for(int r=0;a;r++,a>>=w)for(Q v=Q(a)&((1u<<w)-1);v;v&=v-1)s.push_back({r,__builtin_ctz(v)});
 return s;
}
Grid make(const Cells &S) {
 Grid g={};for(auto [r,c]:S)g[r+O]|=1u<<(c+O);return g;
}
U code(const Cells&S){return canon(make(S));}
Grid fringe(const Grid &g){
 Grid f={};
 for(int i=1;i+1<L;i++)f[i]=((g[i]>>1)|(g[i]<<1)|g[i-1]|g[i+1])&~g[i];
 return f;
}
void growSingle(Grid &g,const Grid&f,Set&out){
 for(int r=1;r+1<L;r++)for(Q a=f[r];a;a&=a-1){
    Q v=a&-a;g[r]|=v;out.insert(canon(g));g[r]^=v;
 }
}
void growCross(Grid &g,const Grid&f,Set&out){
 for(int r=1;r+1<L;r++){
  Q M=(f[r-1]|f[r+1]|f[r]|(f[r]<<1)|(f[r]>>1))&
     ~(g[r-1]|g[r+1]|g[r]|(g[r]<<1)|(g[r]>>1));
  for(;M;M&=M-1){
   Q v=M&-M,w=v|(v<<1)|(v>>1);g[r-1]|=v;g[r]|=w;g[r+1]|=v;
   out.insert(canon(g));g[r-1]^=v;g[r]^=w;g[r+1]^=v;
  }
 }
}
Set family(int area, int crosses,U X){
 int slack=area-5*crosses;
 vector<vector<Set>> S(crosses+1,vector<Set>(slack+1));
 S[1][0].insert(X);
 for(int x=1;x<=crosses;x++)for(int s=0;s<=slack;s++){
   if(x==crosses&&s==slack)continue;
   auto &A=S[x][s];
   if(A.empty())continue;
   cerr<<"stage "<<x<<" "<<s<<" "<<A.size()<<"\n";
   for(U k:A){Grid g=make(decode(k));Grid f=fringe(g);
    if(x<crosses)growCross(g,f,S[x+1][s]);
    if(s<slack)growSingle(g,f,S[x][s+1]);
   }
   Set{}.swap(A);
 }
 return move(S[crosses][slack]);
}
vector<vector<U>> gen(int N){
 vector<vector<U>> R(N+1);R[1]={code({{0,0}})};
 for(int n=2;n<=N;n++){Set S;for(U k:R[n-1]){Grid g=make(decode(k));growSingle(g,fringe(g),S);}
  R[n].assign(S.begin(),S.end());sort(R[n].begin(),R[n].end());
 }
 return R;
}
Ori orients(U key){
 Cells S=decode(key);
 set<vector<int>> oi;
 for(int i=0;i<8;i++){
  vector<int> v;
  for(auto [x,y]:S){if(i&4)swap(x,y);if(i&1)x=-x;if(i&2)y=-y;v.push_back(64*x+y);}
  sort(v.begin(),v.end());int z=v[0];for(int &a:v)a-=z;oi.insert(v);
 }
 return Ori(oi.begin(),oi.end());
}
static Q loc[4096];
Masks place(const vector<int>&F,const Ori&os){
 Masks p;
 for(auto &o:os)for(int base:F){
  Q m=0; bool ok=true;
  for(int offset:o){Q x=loc[base+offset];if(!x){ok=false;break;}m|=x;}
  if(ok)p.push_back(m);
 }
 return p;
}
bool two(const Masks&M){for(size_t i=0;i<M.size();i++)for(size_t j=i+1;j<M.size();j++)if(!(M[i]&M[j]))return true;return false;}
bool three(const Masks&M){for(size_t i=0;i<M.size();i++)for(size_t j=i+1;j<M.size();j++)if(!(M[i]&M[j])){
 Q m=M[i]|M[j];for(size_t k=j+1;k<M.size();k++)if(!(m&M[k]))return true;
 }return false;}
bool conn(const Cells&S){
 set<Cell> A(S.begin(),S.end()),seen; Cells q={S[0]};seen.insert(S[0]);
 for(size_t j=0;j<q.size();j++){
 auto [x,y]=q[j]; for(auto z:Cells{{x+1,y},{x-1,y},{x,y-1},{x,y+1}})if(A.count(z)&&!seen.count(z)){q.push_back(z);seen.insert(z);}
 }
 return seen.size()==S.size();
}
string cells(const Cells&S){string o="[";bool first=true;for(auto [x,y]:S){if(!first)o+=",";first=false;o+="["+to_string(x)+","+to_string(y)+"]";}return o+"]";}
int main(int argc,char**argv){
 int n=argc>1?stoi(argv[1]):21;
 if(n<15||n>21) return 2;
 for(Q x=0;x<2048;x++){Q u=x;for(int i=0;i<11;i++){revs[x]=(revs[x]<<1)|(u&1);u>>=1;}}
 U X=code({{0,1},{1,0},{1,1},{1,2},{2,1}});
 Cells T={{0,0},{0,1},{1,0},{1,1},{1,2},{2,1}};U P=code(T);Ori op=orients(P);
 set<U> del;
 for(size_t i=0;i<T.size();i++){Cells S=T;S.erase(S.begin()+i);if(conn(S))del.insert(code(S));}
 assert(del.count(X));del.erase(X);
 vector<Ori> od;for(U k:del)od.push_back(orients(k));
 vector<vector<U>> sh=gen(n/2);
 vector<pair<int,Ori>> tests;
 for(int i=2;i<=n/2;i++)for(U k:sh[i])if(k!=P) tests.push_back({i,orients(k)});
 Set Fs=family(n,3,X);cerr<<"family "<<Fs.size()<<"\n";
 size_t p2=0,pent=0,valid=0,iter=0;
 vector<Cells> witnesses;
 for(U K:Fs){
  ++iter;Cells V=decode(K);vector<int> f;int ix=0;
  for(auto [x,y]:V){int z=1024+16+64*x+y;loc[z]=Q(1)<<ix++;f.push_back(z);}
  const auto mp=place(f,op);
  if(two(mp)&&!three(mp)){
   p2++;bool compatible=true;
   for(auto &o:od)if(!three(place(f,o))){compatible=false;break;}
   if(compatible){
    pent++;bool good=true;
    for(auto &[sz,o]:tests){const auto m=place(f,o);if(two(m)&&(sz*3>n||!three(m))){good=false;break;}}
    if(good){++valid;if(witnesses.size()<16)witnesses.push_back(V);cerr<<"WITNESS "<<cells(V)<<"\n";}
   }
  }
  for(int z:f)loc[z]=0;
  if(iter%500000==0)cerr<<"screened "<<iter<<" "<<p2<<" "<<pent<<" "<<valid<<"\n";
 }
 cout<<"{\"area\":"<<n<<",\"multiplicity\":2,\"target\":"<<cells(T)<<",\"family\":"<<Fs.size()<<",\"exactlyTwo\":"<<p2<<",\"compatible\":"<<pent<<",\"valid\":"<<valid<<",\"witnesses\":[";
 for(size_t i=0;i<witnesses.size();i++){if(i)cout<<",";cout<<cells(witnesses[i]);}cout<<"]}\n";
}

