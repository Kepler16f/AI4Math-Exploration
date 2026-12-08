#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

using U64=uint64_t;
using U=__uint128_t;
using P=std::pair<int,int>;
using Shape=std::vector<P>;
const int dx[4]={1,-1,0,0},dy[4]={0,0,1,-1};
struct Hash {
  static U64 mix(U64 x){ x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL; x=(x^(x>>27))*0x94d049bb133111ebULL; return x^(x>>31); }
  size_t operator()(U k) const {return mix((U64)k ^ mix((U64)(k>>64)));}
};
using Set=std::unordered_set<U,Hash>;
using Map=std::unordered_map<U,U64,Hash>;
using Orient=std::vector<Shape>;
int N, K, target; std::vector<int> deletionIDs;
std::array<std::vector<U>,10> free_sh;
std::array<std::unordered_map<U,int,Hash>,10> fixed;
std::array<std::vector<Orient>,10> ori;

U mk_key(const Shape &s, int minx, int miny, int maxx, int maxy, int t) {
  U64 b[16]={}; const int w=maxx-minx, h=maxy-miny;
  for(auto [x,y]:s){
    x-=minx; y-=miny;
    if(t&1) x=w-x;
    if(t&2) y=h-y;
    if(t&4) std::swap(x,y);
    const unsigned k=32*y+x;
    assert(k<1024);
    b[k>>6]|=1ULL<<(k&63);
  }
  U out=0;
  unsigned prev=0;
  for(unsigned l=0;l<16;l++)while(b[l]) {
    unsigned k=64*l+__builtin_ctzll(b[l]); b[l]&=b[l]-1;
    assert(k>=prev && k-prev<=32); // connected rows overlap across each consecutive row join
    out=(out<<6)|(k-prev); prev=k;
  }
  return out;
}
std::array<int,4> bbox(const Shape&s){
  std::array<int,4>b={s[0].first,s[0].second,s[0].first,s[0].second};
  for(auto [x,y]:s){b[0]=std::min(b[0],x);b[1]=std::min(b[1],y);b[2]=std::max(b[2],x);b[3]=std::max(b[3],y);}
  return b;
}
U canon(const Shape &s) {
  auto [xmin,ymin,xmax,ymax]=bbox(s);
  if(xmax-xmin>=32 || ymax-ymin>=32)return ~U(0);
  U k=~U(0);
  for(int t=0;t<8;t++)k=std::min(k,mk_key(s,xmin,ymin,xmax,ymax,t));
  return k;
}
Shape decode(U k,int n){
  Shape s(n);
  std::array<int,20> d{};
  for(int i=n-1;i>=0;i--){d[i]=k&63;k>>=6;}
  for(int i=0,z=0;i<n;i++) {z+=d[i];s[i]={z&31,z>>5};}
  return s;
}
std::string ascii(U k,int n){
  auto s=decode(k,n);auto [xmin,ymin,xmax,ymax]=bbox(s);
  std::string out;for(int y=0;y<=ymax;y++){if(y)out+='/';for(int x=0;x<=xmax;x++)out+=(std::find(s.begin(),s.end(),P(x,y))==s.end()?'.':'#');}return out;
}
bool has(const Shape&s,int x,int y){return std::find(s.begin(),s.end(),P(x,y))!=s.end();}
void gen_small() {
  free_sh[1]={U(0)};
  for(int n=1;n<=K;n++) {
    auto &F=free_sh[n];
    std::sort(F.begin(),F.end());
    for(int i=0;i<(int)F.size();i++){
      auto s=decode(F[i],n);auto [xmin,ymin,xmax,ymax]=bbox(s);
      Orient o;
      for(int t=0;t<8;t++){
        U a=mk_key(s,xmin,ymin,xmax,ymax,t);
        if(fixed[n].emplace(a,i).second)o.push_back(decode(a,n));
      }
      ori[n].push_back(std::move(o));
    }
    if(n==K)break;
    Set g;
    for(U k:F){
      auto s=decode(k,n);
      for(int i=0;i<n;i++){
        auto [x,y]=s[i];
        for(int d=0;d<4;d++)if(!has(s,x+dx[d],y+dy[d])){
          s.emplace_back(x+dx[d],y+dy[d]);g.insert(canon(s));s.pop_back();
        }
      }
    }
    free_sh[n+1].assign(g.begin(),g.end());
  }
  const std::array<unsigned,10> expected={0,1,1,2,5,12,35,108,369,1285};
  for(int n=1;n<=K;n++) assert(free_sh[n].size()==expected[n]);
}

// For each packing of two 6-cell copies, first attach a simple connecting path;
// every final connected superframe has such a path among its extra cells.
void connect(Shape &s, const Shape &b, int x,int y,int used,std::array<Set,20>& grows){
  int dist=1000;
  for(auto [a,c]:b)dist=std::min(dist,abs(x-a)+abs(y-c));
  if(dist==1){U k=canon(s);if(k!=~U(0))grows[s.size()].insert(k);return;}
  if(used+dist-1>N-12)return;
  for(int d=0;d<4;d++){
    int xx=x+dx[d],yy=y+dy[d];
    if(!has(s,xx,yy)){
      s.emplace_back(xx,yy);
      connect(s,b,xx,yy,used+1,grows);
      s.pop_back();
    }
  }
}

Map collect(){
  std::array<Map,20> layers;
  const auto start=std::chrono::steady_clock::now();
  for(int i=target;i<=target;i++){
    std::array<Set,20> grows;
    auto a=decode(free_sh[6][i],6);
    auto [ax0,ay0,ax,ay]=bbox(a);
    const int R=N-11;
    for(const auto & B:ori[6][i]){
      auto [bx0,by0,bx,by]=bbox(B);
      for(int xx=-bx-R;xx<=ax+R;xx++)for(int yy=-by-R;yy<=ay+R;yy++){
        Shape s=a,b; bool ok=true;
        for(auto [x,y]:B){
          x+=xx;y+=yy;
          if(has(a,x,y)){ok=false;break;}
          b.emplace_back(x,y);s.emplace_back(x,y);
        }
        if(!ok)continue;
        auto [x0,y0,x1,y1]=bbox(s);
        if(x1-x0>=N||y1-y0>=N)continue;
        for(auto [x,y]:a)
          connect(s,b,x,y,0,grows);
      }
    }

    for(int j=12;j<=N;j++) for(U k:grows[j])layers[j][k]|=1ULL<<i;
  }
  // All target masks extend together: process each connected free frame just once.
  std::array<int,22*22> marks{};
  int stamp=0;
  for(int j=12;j<N;j++){
    const size_t suggested=layers[j].size()*5;
    if(suggested>layers[j+1].size())layers[j+1].reserve(suggested);
    for(auto [k,mask]:layers[j]){
      ++stamp;
      auto s=decode(k,j);
      for(auto [x,y]:s)marks[(y+1)*22+x+1]=stamp;
      for(int h=0;h<j;h++){
        auto [x,y]=s[h];
        for(int d=0;d<4;d++){
          int xx=x+dx[d],yy=y+dy[d];
          int z=(yy+1)*22+xx+1;
          if(marks[z]!=stamp){
            marks[z]=stamp;s.emplace_back(xx,yy);
            U q=canon(s);if(q!=~U(0))layers[j+1][q]|=mask;
            s.pop_back();
          }
        }
      }
    }
    auto dt=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    std::cerr<<"LAYER "<<j<<" frames "<<layers[j].size()<<" t="<<dt<<std::endl;
    Map().swap(layers[j]);
  }
  return std::move(layers[N]);
}

// Determine which other piece sizes admit packing number exactly two.
struct Analysis {
  std::vector<int> seen;
  int stamp=0;
  Analysis():seen(1<<N) {}
  int test(U k) {
    ++stamp;
    Shape s=decode(k,N);
    unsigned adj[20];
    for(int i=0;i<N;i++){
      unsigned a=0;
      for(int j=0;j<N;j++)if(abs(s[i].first-s[j].first)+abs(s[i].second-s[j].second)==1) a|=1u<<j;
      adj[i]=a;
    }
    std::vector<unsigned> cur, next;
    for(int i=0;i<N;i++)cur.push_back(1u<<i);
    for(int n=2;n<=N/2;n++){
      next.clear();
      for(unsigned a:cur){
        unsigned b=0;
        for(unsigned z=a;z;z&=z-1)b|=adj[__builtin_ctz(z)];
        b&=~a;
        while(b){
          unsigned l=b&-b;b^=l;
          const unsigned c=a|l;
          if(seen[c]!=stamp){seen[c]=stamp;next.push_back(c);}
        }
      }
      cur.swap(next);

      std::vector<std::vector<unsigned>> pl(free_sh[n].size());
      for(unsigned a:cur){
        int minx=1000, miny=s[__builtin_ctz(a)].second;
        for(unsigned z=a;z;z&=z-1)minx=std::min(minx,s[__builtin_ctz(z)].first);
        int last=minx+32*miny;
        U key=0;
        for(unsigned z=a;z;z&=z-1){
          const auto [x,y]=s[__builtin_ctz(z)];
          const int now=x+32*y,d=now-last;
          assert(d>=0 && d<=32);
          key=(key<<6)|d;
          last=now;
        }
        const auto it=fixed[n].find(key);
        assert(it!=fixed[n].end()); pl[it->second].push_back(a);
      }
      for(size_t id=0;id<pl.size();id++) {
        const auto &vec=pl[id];
        bool has2=false,has3=false;
        for(size_t i=0;i<vec.size()&&!has3;i++)for(size_t j=i+1;j<vec.size()&&!has3;j++)if(!(vec[i]&vec[j])){
          if(n*3>N)return n;
          has2=true;
          unsigned u=vec[i]|vec[j];
          for(size_t k=j+1;k<vec.size();k++)if(!(u&vec[k])){has3=true;break;}
        }
        const bool donor=n==5&&std::find(deletionIDs.begin(),deletionIDs.end(),(int)id)!=deletionIDs.end();
        if(donor&&!has3)return 20; // donor mark
        if(n==6&&(int)id==target){assert(has2);if(has3)return 21;continue;}
        if(has2&&!has3)return n;
      }
    }
    return 0;
  }
};


int main(int argc,char**argv){
  N=argc>1?atoi(argv[1]):18;assert(N==18||N==19);K=N/2;gen_small();
  Shape targetPoints={{0,0},{1,0},{2,0},{0,1},{1,1},{0,2}};
  U q=canon(targetPoints);
  target=std::find(free_sh[6].begin(),free_sh[6].end(),q)-free_sh[6].begin();
  assert(target<35);
  for(int i=0;i<6;i++){
    Shape d=targetPoints;d.erase(d.begin()+i);
    std::array<bool,5> found{};std::vector<int> todo={0};found[0]=true;
    for(size_t z=0;z<todo.size();z++)for(int t=0;t<5;t++)
      if(!found[t]&&abs(d[t].first-d[todo[z]].first)+abs(d[t].second-d[todo[z]].second)==1)
        {found[t]=true;todo.push_back(t);}
    if(todo.size()!=5)continue;
    U k=canon(d);int id=std::find(free_sh[5].begin(),free_sh[5].end(),k)-free_sh[5].begin();
    assert(id<12);
    if(std::find(deletionIDs.begin(),deletionIDs.end(),id)==deletionIDs.end()){
      deletionIDs.push_back(id);std::cerr<<"DONOR "<<id<<" "<<ascii(k,5)<<std::endl;
    }
  }
  auto P=collect();
  std::array<unsigned long,22> counts{};
  Analysis A;
  int hits=0;
  for(auto &[q,w]:P){
    const int why=A.test(q);counts[why]++;
    if(why==0){hits++;std::cout<<"WITNESS "<<target<<" "<<ascii(free_sh[6][target],6)<<" "<<ascii(q,N)<<"\n";}
  }
  std::cout<<"AREA "<<N<<" C-pair frames "<<P.size()<<" distinguishing "<<hits<<" reasons";
  for(int k=0;k<(int)counts.size();k++)if(counts[k])std::cout<<" "<<k<<":"<<counts[k];
  std::cout<<"\n";
}
