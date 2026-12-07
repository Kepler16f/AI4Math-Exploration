// Exact restricted area-18, 19, or 20 heptomino search.
// Every distinguishing frame of area 18 has multiplicity 2 and is partitioned
// by three disjoint copies of every connected six-cell deletion. The code
// uses full D4 and exact translated-placement packing through area 9.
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
};

bool conn(const Sh &F){
  int n=(int)F.size(); unsigned used=1,q=1;while(q){int i=__builtin_ctz(q);q&=q-1;for(auto d:ds){P v=F[i]+d;auto it=find(F.begin(),F.end(),v);if(it==F.end())continue;unsigned b=1u<<(it-F.begin());if(!(used&b)){used|=b;q|=b;}}}return used==((1u<<n)-1);
}
void print(const Sh& F){for(auto [x,y]:F)cout<<x<<","<<y<<";";}

Sh shape(const vector<string>& rows){
 Sh F;for(int y=0;y<(int)rows.size();y++)for(int x=0;x<(int)rows[y].size();x++)if(rows[y][x]=='#')F.push_back({x,y});
 return canonical(F);
}
int index_of(int n,const Sh& s){
 int i=int(lower_bound(by[n].begin(),by[n].end(),s)-by[n].begin());
 if(i>=(int)by[n].size()||by[n][i]!=s)abort();
 return i;
}
void extend(const Sh& f,int did,set<Sh>& out){
 for(const Sh &s : os[6][did]){
  set<P> origins;
  for(P p:f)for(P d:ds)for(P q:s)origins.insert(p+d-q);
  for(P o:origins){
   Sh g=f;bool overlap=false;
   for(P q:s){
    P z=q+o;
    if(binary_search(f.begin(),f.end(),z)){overlap=true;break;}
    g.push_back(z);
   }
   if(!overlap)out.insert(canonical(g));
  }
 }
}
void extendUnit(const Sh& f,set<Sh>& out){
 for(P p:f)for(P d:ds){P z=p+d;if(binary_search(f.begin(),f.end(),z))continue;
  Sh g=f;g.push_back(z);out.insert(canonical(g));
 }
}
int main(int argc,char**argv){
 int N=argc>=2?atoi(argv[1]):18;if(N<18||N>20)abort();
 int only=argc>=3?atoi(argv[2]):-1;
 init();
 vector<Sh> targets={shape({"#...","#...","####",".#.."}),shape({"#...#","#####"}),shape({".#..","####",".#..",".#.."}),shape({"###","#.#",".##"})};
 for(int t=0;t<(int)targets.size();t++){
  if(only!=-1&&t!=only)continue;
  auto s=targets[t];int id=index_of(7,s);
  vector<int> donors;
  for(int j=0;j<7;j++){auto q=s;q.erase(q.begin()+j);if(conn(q))donors.push_back(index_of(6,canonical(q)));}
  sort(donors.begin(),donors.end());donors.erase(unique(donors.begin(),donors.end()),donors.end());
  if(donors.empty())abort();
  int did=donors[0];set<Sh> two;extend(by[6][did],did,two);
  for(int d:donors){
   set<Sh> gg;extend(by[6][d],d,gg);if(gg.size()<two.size()){did=d;two=move(gg);}
  }
  // Contract each donor and each filler to a connected contact graph.
  // Growing a connected prefix from one donor covers every final frame.
  const int fillers=N-18;
  set<Sh> st[4][3];
  st[1][0].insert(by[6][did]);
  st[2][0]=two;
  for(int a=1;a<=3;a++)for(int b=0;b<=fillers;b++){
   if(a==3&&b==fillers)break;
   for(const Sh& f:st[a][b]){
    if(a<3 && !(a==1&&b==0))extend(f,did,st[a+1][b]);
    if(b<fillers)extendUnit(f,st[a][b+1]);
   }
   if(a!=2||b!=0)st[a][b].clear();
  }
  const auto &three=st[3][fillers];
  size_t n2=0,afterdonors=0,good=0;
  for(const Sh &f:three){
   Candidate c(f);if(!c.go(c.masks(7,id),2,0,0))continue;n2++;
   bool fail=false;
   for(int d:donors)if(!c.go(c.masks(6,d),3,0,0)){fail=true;break;}
   if(fail)continue;afterdonors++;
   for(int n:{7,6,5,8,9,4,3,2,1}){
    // area20 may have a priori rivals of size10; any such rival contains
    // a connected 8-cell subshape, necessarily also of packing count2.
    for(int j=0;j<(int)by[n].size();j++)if(!(n==7&&j==id)&&c.tie(n,j,2)){fail=true;break;}
    if(fail)break;
   }
   if(fail)continue;
   if(!good){cout<<"FOUND "<<t<<" ";print(f);cout<<endl;}
   good++;
  }
  cout<<"STATS "<<N<<" "<<t<<" "<<id<<" "<<did<<" "<<two.size()<<" "<<three.size()<<" "<<n2<<" "<<afterdonors<<" "<<good<<endl;
 }
}
