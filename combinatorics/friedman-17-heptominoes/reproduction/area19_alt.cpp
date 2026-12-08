#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using Point=pair<int,int>;
using Shape=vector<Point>;
using Mask=uint32_t;
const array<Point,4> dirs={Point{1,0},Point{0,-1},Point{-1,0},Point{0,1}};
Point add(Point p,Point q){return {p.first+q.first,p.second+q.second};}
Point sub(Point p,Point q){return {p.first-q.first,p.second-q.second};}
Shape loc(Shape s){
 sort(s.begin(),s.end());const auto p=s.front();
 for(auto &q:s)q=sub(q,p);
 return s;
}
vector<Shape> orbit(const Shape &s){
 set<Shape> z;
 for(int f=0;f<2;++f){
  Shape q=s;
  if(f)for(auto &p:q)p.second=-p.second;
  for(int i=0;i<4;++i){
   z.insert(loc(q));
   for(auto &p:q)p={-p.second,p.first};
  }
 }
 return {z.begin(),z.end()};
}
Shape keyFast(const Shape &s){
 // Shift by minima separately. Valid class signature, distinct from
 // anchor-to-lex-first normalization used for translations.
 Shape out;
 for(int f=0;f<2;++f){
  Shape q=s;
  if(f)for(auto &p:q)p.second=-p.second;
  for(int i=0;i<4;++i){
   int x=32,y=32;for(auto p:q)x=min(x,p.first),y=min(y,p.second);
   Shape r=q;for(auto &p:r)p=sub(p,{x,y});sort(r.begin(),r.end());
   if(out.empty()||r<out)out=move(r);
   for(auto &p:q)p={-p.second,p.first};
  }
 }
 return out;
}
struct Hasher{
 size_t operator()(const Shape& s)const{
   size_t h=0x7457ab33;
   for(auto p:s){h^=(size_t)(p.first*64+p.second)+0x9e3779b97f4a7c15ull+(h<<6)+(h>>2);}
   return h;
 }
};
using Pool=unordered_set<Shape,Hasher>;
Shape ascii(vector<string> const &r){
 Shape s;for(int y=0;y<(int)r.size();y++)for(int x=0;x<(int)r[y].size();x++)if(r[y][x]=='#')s.emplace_back(x,y);
 return keyFast(s);
}
bool connected(const Shape&s){
 set<Point> left(s.begin(),s.end());Shape st{*left.begin()};left.erase(st.back());
 while(!st.empty()){auto p=st.back();st.pop_back();for(auto d:dirs){auto z=add(p,d);if(left.erase(z))st.push_back(z);}}
 return left.empty();
}
void print(const Shape &s){
 for(auto p:s)cout<<p.first<<','<<p.second<<';';
}
set<Point> border(const Shape& s){
 set<Point> b;
 for(auto p:s)for(auto d:dirs){auto z=add(p,d);if(!binary_search(s.begin(),s.end(),z))b.insert(z);}
 return b;
}
Pool grow(const Pool &p, const vector<Shape> &o){
 Pool next;
 for(auto &s:p){
  const auto B=border(s);
  for(auto &q:o){
   set<Point> candidates;
   for(auto z:B)for(auto a:q)candidates.insert(sub(z,a));
   for(auto t:candidates){
    Shape w=s;
    for(auto a:q){
      Point x=add(a,t);
      if(binary_search(s.begin(),s.end(),x))break;
      w.push_back(x);
    }
    if(w.size()==s.size()+q.size())next.insert(keyFast(w));
   }
  }
 }
 return next;
}
struct Frame{
 Shape s;unordered_map<int,Mask> points;
 vector<Mask> ad;
 Frame(Shape shape):s(move(shape)),ad(s.size(),0){
  for(int i=0;i<(int)s.size();i++)points.emplace(code(s[i]),Mask{1}<<i);
  for(int i=0;i<(int)s.size();i++)for(auto d:dirs){auto got=points.find(code(add(s[i],d)));if(got!=points.end())ad[i]|=got->second;}
 }
 static int code(Point p){return (p.first+24)*64+(p.second+24);}
 vector<Mask> placements(const vector<Shape>& o)const{
  set<Mask> out;
  for(auto &q:o)for(auto t:s){
   Mask m=0;
   for(auto a:q){
    const auto hit=points.find(code(add(a,t)));
    if(hit==points.end()){m=0;break;}
    m|=hit->second;
   }
   if(m)out.insert(m);
  }
  return {out.begin(),out.end()};
 }
 bool pack(const vector<Mask>& a,int need, size_t i=0, Mask used=0) const{
  if(need==0)return true;
  for(;i+need<=a.size();i++)if(!(a[i]&used) && pack(a,need-1,i+1,used|a[i]))return true;
  return false;
 }
 Shape asShape(Mask a)const{
  Shape q;for(int j=0;j<(int)s.size();j++)if(a>>j&1)q.push_back(s[j]);
  return q;
 }
 map<Shape,vector<Mask>> groups(int n)const{
  map<Shape,vector<Mask>> g;
  unordered_set<Mask> cur;
  for(int i=0;i<(int)s.size();i++)cur.insert(Mask{1}<<i);
  for(int k=1;k<=n;k++){
   unordered_set<Mask> nex;
   for(Mask m:cur){
    if(k>=2)g[keyFast(asShape(m))].push_back(m);
    if(k==n)continue;
    Mask b=0;
    for(Mask x=m;x;x&=x-1)b|=ad[countr_zero(x)];
    b&=~m;
    while(b){Mask lo=b&-b;b^=lo;nex.insert(m|lo);}
   }
   cur=move(nex);
  }
  return g;
 }
};
array<Mask,2> disjoint2(const vector<Mask> &v){
 for(auto a:v)for(auto b:v)if(!(a&b))return {a,b};
 return {0,0};
}
int checker(const Frame &F, const Shape &target, bool dump){
 auto groups=F.groups((int)F.s.size()/2);
 for(int n:{8,7,9,6,5,4,3,2})for(auto &[r,p]:groups){
    if((int)r.size()!=n||r==target)continue;
    auto v=disjoint2(p);
    if(!v[0])continue;
    if((int)F.s.size()>=3*n && F.pack(p,3))continue;
    if(dump){cout<<"TIE F ";print(F.s);cout<<" R ";print(r);cout<<" A ";print(F.asShape(v[0]));
             cout<<" B ";print(F.asShape(v[1]));cout<<'\n';}
    return n;
 }
 return 0;
}
int main(int argc,char**argv){
 int tid=argc>1?atoi(argv[1]):0;
 auto target=tid==0?ascii({"#...","#...","####",".#.."}):
                    ascii({".#..","####",".#..",".#.."});
 set<Shape> dg;
 for(int i=0;i<7;i++){
  Shape s=target;s.erase(s.begin()+i);
  if(connected(s))dg.insert(keyFast(s));
 }
 vector<Shape> donors(dg.begin(),dg.end());
 vector<vector<Shape>> orientations;
 for(auto q:donors)orientations.push_back(orbit(q));
 for(size_t i=0;i<donors.size();i++){
    cerr<<"DONOR "<<i<<" ";
    for(auto p:donors[i])cerr<<p.first<<","<<p.second<<";";
    cerr<<'\n';
 }
 int d=argc>2?atoi(argv[2]):0, n=argc>3?atoi(argv[3]):19;
 if(d<0 || d>=(int)donors.size()||n<18||n>19)return 4;
 auto o=orientations.at(d);
 auto targetO=orbit(target);
 const vector<Shape> unit={Shape{Point{0,0}}};
 Pool a{donors[d]};
 auto b=grow(a,o);
 auto c=grow(b,o);
 Pool D;
 if(n==18)D=move(c);
 else{
  D=grow(c,unit);
  // With a filler, its first addition can occur after the first, second,
  // or third donor. These are all connected contact traversal orders.
  auto b1=grow(b,unit);
  b1.merge(grow(grow(a,unit),o));
  D.merge(grow(b1,o));
 }
 unsigned two=0, all=0, good=0;
 array<unsigned,8> allMasks{}, targetMasks{};
 array<unsigned,10> hist{};array<unsigned,4> tripleHistogram{};
 for(auto &s:D){
  Frame F(s);
  auto v=F.placements(targetO);
  bool targetPair=F.pack(v,2);
  if(targetPair)++two;
  int tripleDonors=0, flags=0;
  for(int j=0;j<(int)donors.size();j++){
   if(j==d||F.pack(F.placements(orientations[j]),3)){tripleDonors++;flags|=1<<j;}
  }
  ++allMasks[flags];
  if(!targetPair)continue;
  ++targetMasks[flags];
  ++tripleHistogram[tripleDonors];
  if(tripleDonors!=(int)donors.size())continue;
  ++all;
  int kind=checker(F,target,true);
  if(kind)++hist[kind];
  else {++good;cout<<"WIN ";print(F.s);cout<<'\n';}
 }
 cout<<"SUMMARY target "<<tid<<" donor "<<d<<" n "<<n<<" families "<<D.size()<<" two "<<two
     <<" all "<<all<<" good "<<good<<" twin-rival-sizes ";
 for(int j=1;j<10;j++)if(hist[j])cout<<j<<":"<<hist[j]<<",";
 cout<<" mandatory-triple-counts ";for(size_t j=0;j<=donors.size();j++)cout<<j<<":"<<tripleHistogram[j]<<",";
 cout<<endl;
 cout<<"MASKS all_frames ";for(size_t j=0;j<allMasks.size();j++)if(allMasks[j])cout<<j<<":"<<allMasks[j]<<",";
 cout<<" target_pair_frames ";for(size_t j=0;j<targetMasks.size();j++)if(targetMasks[j])cout<<j<<":"<<targetMasks[j]<<",";
 cout<<endl;
}
