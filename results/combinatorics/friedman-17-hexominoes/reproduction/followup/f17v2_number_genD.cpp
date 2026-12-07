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
    int S=(int)f.size()/(k+1)+1;if(S>9)abort();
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
Sh append_generic(Sh F, int n,int id){
 auto &o=os[n][id];
 for(int iter=0;iter<100;iter++){
  auto v=Rand(o);auto u=Rand(F)+Rand(ds)-Rand(v);bool ok=true;
  for(auto &p:v){p=p+u;if(find(F.begin(),F.end(),p)!=F.end()){ok=false;break;}}
  if(ok){F.insert(F.end(),v.begin(),v.end());return F;}
 }
 auto a=*max_element(F.begin(),F.end());auto v=o[0];auto u=a+P{1,0}-v[0];for(auto &p:v)p=p+u;
 F.insert(F.end(),v.begin(),v.end());return F;
}
bool conn(const Sh &F){
  int n=(int)F.size(); unsigned used=1,q=1;while(q){int i=__builtin_ctz(q);q&=q-1;for(auto d:ds){P v=F[i]+d;auto it=find(F.begin(),F.end(),v);if(it==F.end())continue;unsigned b=1u<<(it-F.begin());if(!(used&b)){used|=b;q|=b;}}}return used==((1u<<n)-1);
}
vector<vector<int>> dels;
int target_score(const Candidate &C, int id,int k){
  auto M=C.masks(6,id);int pf=k;while(pf&&!C.go(M,pf,0,0))pf--;
  int cost=(k-pf)*13+(C.go(M,k+1,0,0)?13:0);
  for(int q:dels[id]){auto placements=C.masks(5,q);int d=k+1;while(d&&!C.go(placements,d,0,0))d--;cost+=7*(k+1-d);}
  if(cost>=24)return cost+6;
  int S=C.f.size()/(k+1)+1;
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

Sh shift_move(Sh X){
  int xy=rng()%2;int pivot=(xy?Rand(X).second:Rand(X).first);auto step=Rand(ds);
  for(auto &p:X)if((xy?p.second:p.first)>=pivot)p=p+step;
  sort(X.begin(),X.end());
  if(adjacent_find(X.begin(),X.end())!=X.end()||!conn(X))return {};
  return normalize(X);
}
int main(int argc,char**argv){
 init();rng.seed(atoi(argv[1]));const int N=atoi(argv[2]), lim=atoi(argv[3]);const int id=24,k=2;
 for(auto &s:by[6]){set<int> q;for(int i=0;i<6;i++){auto w=s;w.erase(w.begin()+i);auto w2=canonical(w);auto p=find(by[5].begin(),by[5].end(),w2);if(p!=by[5].end())q.insert(int(p-by[5].begin()));}dels.emplace_back(q.begin(),q.end());}
 vector<Sh> seeds;int sz;while(cin>>sz){Sh f(sz);for(auto &[x,y]:f)cin>>x>>y;seeds.push_back(f);}
 int minscore=100000;
 for(int it=0;it<lim;it++){
   Sh F;
   switch(rng()%5){
    case 0: case 1: {
     if(!seeds.empty()){F=Rand(seeds);while((int)F.size()>N){
       bool stop=false;for(int rt=0;rt<60;rt++){Sh G=F;G.erase(G.begin()+rng()%F.size());if(conn(G)){F=G;stop=true;break;}}if(!stop){F.clear();break;}
     }
     if(!F.empty())break;}
    }
    [[fallthrough]];
    case 2: {F=by[6][id];F=append_copy(F,id);break;}
    default: {int j=Rand(dels[id]);F=by[5][j];F=append_generic(F,5,j);F=append_generic(F,5,j);break;}
   }
   while((int)F.size()<N)append_cell(F);
   F=normalize(F);
   int current;{Candidate C(F);current=target_score(C,id,k);}
   for(int j=0;j<750&&current;j++){
     Sh G=(rng()%6==0)?shift_move(F):propose(F);if(G.empty()||F==G)continue;
     if(rng()%7==0)G=propose(G);
     int cost;{Candidate C(G);cost=target_score(C,id,k);}
     if(cost==INT_MAX)continue;
     double t=(750-j)/750.;double temp=0.35+(it%5+2.)*t*t;
     if(cost>current&&(rng()%100000)*.00001>=exp(-double(cost-current)/temp))continue;
     F=G;current=cost;
     if(current<minscore){minscore=current;cerr<<it<<" "<<j<<" best "<<current<<endl;}
   }
   if(!current){
     {Candidate C(F);if(!C.check(id,k)||C.go(C.masks(6,id),3,0,0))abort();}
     cout<<"FOUND "<<id<<" "<<N<<" "<<k<<" TARGET ";print(by[6][id]);cout<<" FRAME ";print(F);cout<<endl;
     return 0;
   }
   if(it%500==0)cerr<<"searched "<<it<<" best "<<minscore<<endl;
 }
 cerr<<"searched "<<lim<<" best "<<minscore<<endl;
}
