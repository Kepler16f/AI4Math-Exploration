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
int main(int argc,char**argv){init();int seed=argc>1?atoi(argv[1]):1, lim=argc>2?atoi(argv[2]):60; rng.seed(seed);
 for(auto &s:by[6]){set<int> q;for(int i=0;i<6;i++){auto w=s;w.erase(w.begin()+i);auto w2=canonical(w);auto p=find(by[5].begin(),by[5].end(),w2);if(p!=by[5].end())q.insert(int(p-by[5].begin()));}dels.emplace_back(q.begin(),q.end());}
 vector<int> best(35,31);int eligible=0;
 for(int it=0;it<6*lim;it++){
   int ids[]={4,11,12,13,23,24};
   int id=ids[it%6];
   int vertices1=0,vertices3=0,edges=0;
   for(auto p:by[6][id]) {
    int deg=0;for(auto d:ds)if(find(by[6][id].begin(),by[6][id].end(),p+d)!=by[6][id].end())deg++;
    vertices1+=(deg==1);vertices3+=(deg>=3);edges+=deg;
   }
   if(vertices1==2&&vertices3==0&&edges==10)continue;
   int k=2+(rng()%7==0);
   int lo[]={0,0,18,20,25,30}; int hi[]={0,0,19,23,29,30};
   int l=lo[k], h=min(best[id]-1,hi[k]);if(l>h)continue;
   if(best[id]==18)continue;
   if(k==5&&rng()%2)continue;
   int n=l+rng()%(h-l+1);
   Sh F=by[6][id];for(int j=1;j<k;j++)F=append_copy(F,id);while((int)F.size()<n)append_cell(F);
   F=normalize(F);
   int current;{Candidate C(F);current=target_score(C,id,k);}
   for(int j=0;j<400&&current;j++){
     Sh G=propose(F);if(F==G)continue;
     int cost;{Candidate C(G);cost=target_score(C,id,k);}
     if(cost==INT_MAX)continue;
     double temp=1.2+3.*(400-j)/400;
     if(cost>current&&(rng()%100000)*.00001>=exp(-double(cost-current)/temp))continue;
     F=G;current=cost;
   }
   if(!current){
     {Candidate C(F);if(!C.check(id,k))abort();}
     best[id]=n;
     cout<<"FOUND "<<id<<" "<<n<<" "<<k<<" TARGET ";print(by[6][id]);cout<<" FRAME ";print(F);cout<<endl;
   }
   if(++eligible%100==0) {cerr<<"searched "<<eligible<<" best";for(int n:best)cerr<<" "<<n;cerr<<endl;}
 }
 cerr<<"best";for(int n:best)cerr<<" "<<n;cerr<<endl;
}
