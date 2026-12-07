#include <bits/stdc++.h>
using namespace std;
using P=pair<int,int>; using Sh=vector<P>;
const P ds[4] = {{1,0},{-1,0},{0,1},{0,-1}};
P operator+(P p,P q){return {p.first+q.first,p.second+q.second};}
P operator-(P p,P q){return {p.first-q.first,p.second-q.second};}
Sh normalize(Sh x){int a=INT_MAX,b=INT_MAX;for(auto p:x){a=min(a,p.first);b=min(b,p.second);}for(auto &p:x)p=p-P{a,b};sort(x.begin(),x.end());return x;}
Sh transform(Sh s,int k){for(auto &[x,y]:s){if(k&1)swap(x,y);if(k&2)x=-x;if(k&4)y=-y;}return normalize(s);}
vector<Sh> allorient(Sh s){set<Sh> t;for(int k=0;k<8;k++)t.insert(transform(s,k));return vector<Sh>(t.begin(),t.end());}
Sh canonical(Sh s){return allorient(s)[0];}
vector<Sh> by[10];vector<vector<Sh>> os[10];
vector<vector<vector<int>>> encoded[10];
void init(){by[1]={Sh{{0,0}}};for(int k=2;k<=9;k++){set<Sh> z;for(auto &s:by[k-1])for(auto p:s)for(auto d:ds){auto q=p+d;if(find(s.begin(),s.end(),q)!=s.end())continue;auto t=s;t.push_back(q);z.insert(canonical(t));}by[k].assign(z.begin(),z.end());}
 for(int k=1;k<=9;k++)for(auto &s:by[k]){auto z=allorient(s);os[k].push_back(z);vector<vector<int>> w;for(auto &v:z){vector<int> codes;for(auto p:v){auto q=p-v[0];codes.push_back(q.first*128+q.second);}w.push_back(codes);}encoded[k].push_back(w);}
}
int indexBoard[128*128];
struct Candidate{
  Sh f; vector<int> cells;
  Candidate(Sh F):f(F){int n=0;for(auto [x,y]:f){int h=(x+45)*128+(y+45);cells.push_back(h);indexBoard[h]=1+n++;}}
  ~Candidate(){for(auto h:cells)indexBoard[h]=0;}
  vector<unsigned> masks(int n,int id) const {
   vector<unsigned> M;
   for(auto &o:encoded[n][id])for(int h:cells){
     unsigned w=0;
     for(int e:o){int j=indexBoard[h+e];if(!j){w=0;break;}w|=(1u<<(j-1));}
     if(w)M.push_back(w);
   }
   return M;
  }
  bool go(const vector<unsigned>& M,int k,int i,unsigned used) const {
    if(k==0)return true;
    if(M.size()-i<(unsigned)k)return false;
    for(;i<=int(M.size())-k;i++)if(!(M[i]&used))
      if(go(M,k-1,i+1,used|M[i]))return true;
    return false;
  }
  bool tie(int n,int id,int k) const{
    auto M=masks(n,id);int N=(int)f.size();
    if(N>=n*(k+1)&&go(M,k+1,0,0))return false;
    return go(M,k,0,0);
  }
  bool check(int id,int k) const {
    int S=(int)f.size()/k;if(S>9)abort();
    for(int n:{6,5,4,7,8,9,3,2,1}){
     if(n>S)continue;
     for(int i=0;i<(int)by[n].size();i++)
      if(!(n==6&&i==id)&&tie(n,i,k))return false;
    }
    return true;
  }
};
mt19937 rng;
template<class Q> auto Rand(const Q &q) {return q[rng()%std::size(q)];}
Sh append_copy(Sh F, int id){
 auto &o=os[6][id];
 for(int iter=0;iter<60;iter++){
  auto v=Rand(o);auto u=Rand(F)+Rand(ds)-Rand(v);bool ok=true;
  for(auto &p:v){p=p+u;if(find(F.begin(),F.end(),p)!=F.end()){ok=false;break;}}
  if(ok){F.insert(F.end(),v.begin(),v.end());return F;}
 }
 auto a=*max_element(F.begin(),F.end());auto v=o[0];auto u=a+P{1,0}-v[0];for(auto &p:v)p=p+u;
 F.insert(F.end(),v.begin(),v.end());return F;
}
void append_cell(Sh &F){for(;;){auto p=Rand(F)+Rand(ds);if(find(F.begin(),F.end(),p)==F.end()){F.push_back(p);return;}}}
void print(Sh F){for(auto [x,y]:F)cout<<x<<","<<y<<";";}
bool conn(const Sh &F){
  int n=(int)F.size(); unsigned used=1,q=1;while(q){int i=__builtin_ctz(q);q&=q-1;for(auto d:ds){P v=F[i]+d;auto it=find(F.begin(),F.end(),v);if(it==F.end())continue;unsigned b=1u<<(it-F.begin());if(!(used&b)){used|=b;q|=b;}}}return used==((1u<<n)-1);
}
vector<vector<int>> dels;
int target_score(const Candidate &C, int id,int k){
  auto M=C.masks(6,id);if(!C.go(M,k,0,0))return INT_MAX;
  if(C.f.size()>=(size_t)(6*(k+1))&&C.go(M,k+1,0,0))return INT_MAX;
  int cost=0;
  for(int q:dels[id]){auto placements=C.masks(5,q);if(!C.go(placements,k+1,0,0))cost+=5;}
  if(cost>=10)return cost+5;
  int S=C.f.size()/k;
  for(int n:{6,5,4,7,8,9,3,2,1})if(n<=S)
   for(int i=0;i<(int)by[n].size();i++)
    if(!(n==6&&i==id)&&C.tie(n,i,k))cost++;
  return cost;
}
Sh propose(Sh F) {
  for(int tt=0;tt<12;tt++){
    P a=Rand(F)+Rand(ds);
    if(find(F.begin(),F.end(),a)!=F.end())continue;
    Sh G=F;size_t i=rng()%F.size();G[i]=a;
    if(conn(G))return normalize(G);
  }
  return F;
}

using Key=array<uint64_t,4>;
uint64_t mix64(uint64_t x){
 x^=x>>30;x*=0xbf58476d1ce4e5b9ull;x^=x>>27;x*=0x94d049bb133111ebull;return x^(x>>31);
}
struct H { size_t operator()(Key a) const {return mix64(a[0]) ^ rotl(mix64(a[1]),17) ^ rotl(mix64(a[2]),30) ^ rotl(mix64(a[3]),48);} };
Key cansmall(const Sh &S){
 int xmin=99,xmax=-99,ymin=99,ymax=-99;
 for(auto [x,y]:S){xmin=min(xmin,x);xmax=max(xmax,x);ymin=min(ymin,y);ymax=max(ymax,y);}
 int n=S.size(); int best[24],A[24]; bool init=false;
 for(int k=0;k<8;k++){
  int i=0;for(auto [x,y]:S){x=(k&1)?xmax-x:x-xmin;y=(k&2)?ymax-y:y-ymin;A[i++]=(k&4)?y*32+x:x*32+y;}
  sort(A,A+n);
  if(!init||lexicographical_compare(A,A+n,best,best+n)){copy(A,A+n,best);init=true;}
 }
 Key key={0,0,0,0};for(int i=0;i<n;i++){int shift=(i*10)&63,k=i*10/64;key[k]|=uint64_t(best[i])<<shift;if(shift>54)key[k+1]|=uint64_t(best[i])>>(64-shift);}
 return key;
}
Sh decode(Key a,int n){
 Sh v;for(int i=0;i<n;i++){int shift=(i*10)&63,k=(i*10)>>6;uint64_t x=a[k]>>shift;if(shift>54)x|=a[k+1]<<(64-shift);x&=1023;v.push_back({int(x/32),int(x%32)});}return v;
}
int idx(P p){return (p.first+45)*128+p.second+45;}
struct Placements{
 vector<P> pts;
 vector<vector<P>> oris;
 Placements(int q):pts(by[5][q]),oris(os[5][q]){}
 void get(Sh F, bool tile, unordered_set<Key,H>& R){
  vector<P> boundary;
  for(auto p:F)indexBoard[idx(p)]=1;
  for(auto p:F)for(auto d:ds){P z=p+d;int i=idx(z);if(indexBoard[i]==0){indexBoard[i]=-1;boundary.push_back(z);}}
  if(tile){
    unordered_set<unsigned> visits;
    for(auto z:boundary)for(int o=0;o<(int)oris.size();o++)for(P anchor:oris[o]){
     P shift=z-anchor;unsigned k=(idx(shift)<<3)|o;if(!visits.insert(k).second)continue;
     bool ok=true;for(auto q:oris[o])if(indexBoard[idx(q+shift)]==1){ok=false;break;}
     if(!ok)continue;
     for(auto q:oris[o])F.push_back(q+shift);
     R.insert(cansmall(F));F.resize(F.size()-5);
    }
  }else{
    for(auto z:boundary){F.push_back(z);R.insert(cansmall(F));F.pop_back();}
  }
  for(auto p:F)indexBoard[idx(p)]=0;
  for(auto p:boundary)indexBoard[idx(p)]=0;
 }
};
int main(int argc,char**argv){init();int N=argc>1?atoi(argv[1]):19;
 vector<int> ids;for(int i=2;i<argc;i++)ids.push_back(atoi(argv[i]));
 if(ids.empty())ids={23};
 int donor=0;for(auto &s:by[6]){set<int> q;for(int i=0;i<6;i++){auto w=s;w.erase(w.begin()+i);auto w2=canonical(w);auto p=find(by[5].begin(),by[5].end(),w2);if(p!=by[5].end())q.insert(int(p-by[5].begin()));}dels.emplace_back(q.begin(),q.end());}
 vector<int> weights(12); // counts of contact-union families at area16, translated from coordinates if supplied.
 int autoWeights[]={3489,153855,104307,22509,42050,15720,17347,118884,17203,77373,10548,142};
 for(int i=0;i<12;i++)weights[i]=autoWeights[i];
 vector<vector<int>> groups(12);
 for(int id:ids) {
  int q=*min_element(dels[id].begin(),dels[id].end(),[&](int a,int b){return weights[a]<weights[b];});
  if(id==11||id==12) {
   Sh donor=id==11?Sh{{0,0},{0,1},{0,2},{1,0},{1,2}}:Sh{{0,0},{0,1},{1,1},{1,2},{2,2}};
   q=find(by[5].begin(),by[5].end(),canonical(donor))-by[5].begin();
   if(find(dels[id].begin(),dels[id].end(),q)==dels[id].end())abort();
  }
  if(id==24){q=9; if(find(dels[id].begin(),dels[id].end(),q)==dels[id].end())abort();} groups[q].push_back(id);
 }
 const int extra=N-15;
 for(int q=0;q<12;q++)if(!groups[q].empty()){
  Placements P(q); vector<vector<unordered_set<Key,H>>> states(4, vector<unordered_set<Key,H>>(extra+1));
  states[1][0].insert(cansmall(by[5][q]));
  for(int u=1;u<=3;u++)for(int e=0;e<=extra;e++){
    if(u==3&&e==extra)continue;
    auto this_set=std::move(states[u][e]);
    cerr<<"STEP "<<q<<" "<<u<<" "<<e<<" "<<this_set.size()<<endl;
    for(auto key:this_set){auto S=decode(key,5*u+e);if(u<3)P.get(S,true,states[u+1][e]);if(e<extra)P.get(S,false,states[u][e+1]);}
  }
  auto final_states=std::move(states[3][extra]);cerr<<"FAMILY "<<q<<" "<<final_states.size()<<endl;
  vector<long> targetCount(35), eligible(35), hit(35);
  for(auto key:final_states){
    auto F=decode(key,N);
    Candidate C(F);
    for(int id:groups[q]){
      auto M=C.masks(6,id);if(!C.go(M,2,0,0)||C.go(M,3,0,0))continue;targetCount[id]++;
      bool ok=true;
      for(int v:dels[id])if(v!=q){auto V=C.masks(5,v);if(!C.go(V,3,0,0)){ok=false;break;}}
      if(!ok)continue;
      eligible[id]++;
      if(!C.check(id,2))continue;
      hit[id]++;
      if(hit[id]<=5){cout<<"FOUND "<<id<<" "<<N<<" "<<2<<" TARGET ";print(by[6][id]);cout<<" FRAME ";print(F);cout<<endl;}
    }
  }
  for(int id:groups[q])cerr<<"RESULT "<<id<<" "<<q<<" "<<targetCount[id]<<" "<<eligible[id]<<" "<<hit[id]<<endl;
 }
}
