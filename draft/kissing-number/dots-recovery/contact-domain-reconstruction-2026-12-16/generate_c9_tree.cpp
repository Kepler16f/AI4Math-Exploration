// Exact integer PSD upper enclosures for near-contact C9.
// For exploratory replay, argument is maximum number of nonzero vector coordinates.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <string>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
constexpr int N=9,M=18,S=1000,L=720,U=961;
using V=array<int,N>;
struct Row {int upper; V witness;};
vector<Row> rows;
array<vector<pair<int,array<int,3>>>,M> indexrows;
array<int,M> values,order;
array<int,3> term(int p,int eta){ // g=-1/2,0,+1/2 respectively
 return {p*(-S)+(p>0?2*p*eta:0),2*abs(p)*eta,p*S+(p<0?-2*p*eta:0)};
}
int eta=15,limit=5;
long long nvec=0,nodes=0,excluded=0,leaves=0;
map<vector<int>,pair<int,V>> best;
ofstream cert;
string prefix;
void make(const V&v){
 int c=0,lo=0,hi=0;array<int,M> a{};
 for(int i=0;i<N;i++)c+=S*v[i]*v[i];
 for(int i=0;i<N;i++){
   int p=v[i]*v[(i+1)%N];c-=2*p*(p>=0?L:U);
   p=v[i]*v[(i+2)%N];c+=p*(p>=0?S:S-2*eta);
   a[i]=v[i]*v[(i+3)%N];a[N+i]=v[i]*v[(i+4)%N];
 }
 vector<int> key(a.begin(),a.end());int gcd0=0;
 for(int x:key)gcd0=gcd(gcd0,abs(x));
 if(!gcd0)return;
 // Same coefficient direction: normalize by gcd, retain smallest (floored) constant.
 // Because all remaining terms are integer multiples of gcd, floor is exact.
 c=c>=0?c/gcd0:-((-c+gcd0-1)/gcd0);
 for(int&x:key)x/=gcd0;
 for(int j=0;j<M;j++){auto q=term(key[j],eta);int m=j<N?2:3;hi+=*max_element(q.begin(),q.begin()+m);lo+=*min_element(q.begin(),q.begin()+m);}
 if(c+lo>=0)return;
 auto it=best.find(key);if(it==best.end()||c<it->second.first)best[key]={c,v};
}
void gen(V&v,int i,int k,bool first){if(i==N){if(k){nvec++;make(v);}return;}v[i]=0;gen(v,i+1,k,first);if(k==limit)return;for(int q=-2;q<=2;q++){if(!q||(first&&q<0))continue;v[i]=q;gen(v,i+1,k+1,false);}v[i]=0;}
void visit(int depth){
 nodes++;
 if(depth==M){leaves++;cert<<"O "<<prefix<<"\n";return;}
 int j=order[depth],m=j<N?2:3;
 for(int z=0;z<m;z++){
  values[j]=z;prefix.push_back(char('0'+z));bool good=true;size_t k=0;int failed=-1;
  for(;k<indexrows[j].size();k++){
   auto [r,d]=indexrows[j][k];rows[r].upper+=d[z];if(rows[r].upper<0){good=false;failed=r;k++;break;}
  }
  if(good)visit(depth+1);else {excluded++;cert<<"R "<<prefix;for(int x:rows[failed].witness)cert<<" "<<x;cert<<"\n";}
  while(k){auto [r,d]=indexrows[j][--k];rows[r].upper-=d[z];}
  prefix.pop_back();
 }
}
int main(int argc,char**argv){if(argc>1)limit=atoi(argv[1]);if(argc>2)eta=atoi(argv[2]);assert(argc==4&&limit>=1&&limit<=N&&eta>=0&&eta<=15);cert.open(argv[3]);assert(cert);V v{};gen(v,0,0,true);
 cout<<"integer vectors "<<nvec<<" distinct active PSD rows "<<best.size()<<endl;
 for(auto &[a,cv]:best){Row r{cv.first,cv.second};int id=rows.size();for(int j=0;j<M;j++)if(a[j]){auto q=term(a[j],eta);int m=j<N?2:3;int maxq=*max_element(q.begin(),q.begin()+m);r.upper+=maxq;for(int&x:q)x-=maxq;indexrows[j].push_back({id,q});}assert(r.upper>=0);rows.push_back(r);}
 best.clear();iota(order.begin(),order.end(),0);stable_sort(order.begin(),order.end(),[](int a,int b){return indexrows[a].size()>indexrows[b].size();});
 cert<<"ORDER";for(int j:order)cert<<" "<<j;cert<<"\n";
 // Most constrained coordinates first. Constraint order itself affects only speed.
 visit(0);cout<<"nodes "<<nodes<<" rejected prefixes "<<excluded<<" open assignments "<<leaves<<" "<<(leaves?"INCOMPLETE":"PASS")<<endl;cert.close();return 0; // Open leaves must be handled by the separate exact verifier.
}
