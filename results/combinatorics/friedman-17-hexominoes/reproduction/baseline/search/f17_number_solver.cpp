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
vector<Sh> by[9];vector<vector<Sh>> os[9];
vector<vector<vector<int>>> encoded[9];
void init(){by[1]={Sh{{0,0}}};for(int k=2;k<=8;k++){set<Sh> z;for(auto &s:by[k-1])for(auto p:s)for(auto d:ds){auto q=p+d;if(find(s.begin(),s.end(),q)!=s.end())continue;auto t=s;t.push_back(q);z.insert(canonical(t));}by[k].assign(z.begin(),z.end());}
 for(int k=1;k<=8;k++)for(auto &s:by[k]){auto z=allorient(s);os[k].push_back(z);vector<vector<int>> w;for(auto &v:z){vector<int> codes;for(auto p:v){auto q=p-v[0];codes.push_back(q.first*128+q.second);}w.push_back(codes);}encoded[k].push_back(w);}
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
    int S=(int)f.size()/k;if(S>8)abort();
    for(int n:{6,5,4,7,8,3,2,1}){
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
int main(int argc,char**argv){init();int seed=argc>1?atoi(argv[1]):1, lim=argc>2?atoi(argv[2]):30000; rng.seed(seed);
 vector<int> best(35,31);
 for(int it=0;it<lim;it++){
   int id=it%35;
   if(best[id]<=16)continue;
   int vertices1=0,vertices3=0,edges=0;
   for(auto p:by[6][id]) {
    int deg=0;for(auto d:ds)if(find(by[6][id].begin(),by[6][id].end(),p+d)!=by[6][id].end())deg++;
    vertices1+=(deg==1);vertices3+=(deg>=3);edges+=deg;
   }
   if(vertices1==2&&vertices3==0&&edges==10)continue;
   int k=2+rng()%4;
   Sh F=by[6][id];for(int j=1;j<k;j++)F=append_copy(F,id);
   int lo[]={0,0,16,20,25,30};
   int hi[]={0,0,17,23,29,30};
   int l=lo[k], h=min(best[id]-1,hi[k]);if(l>h)continue;
   int n=l+rng()%(h-l+1);while((int)F.size()<n)append_cell(F);
   F=normalize(F);
   Candidate c(F);
   if(!c.check(id,k))continue;
   best[id]=n;
   cout<<"FOUND "<<id<<" "<<n<<" "<<k<<" TARGET ";print(by[6][id]);cout<<" FRAME ";print(F);cout<<endl;
 }
 cerr<<"best";for(int n:best)cerr<<" "<<n;cerr<<endl;
}
