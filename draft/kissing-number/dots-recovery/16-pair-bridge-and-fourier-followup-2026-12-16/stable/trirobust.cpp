#include <array>
#include <cassert>
#include <iostream>
#include <cmath>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
using namespace std;
using I=__int128_t;
constexpr int S=10000000;
constexpr I SS=I(S)*S, S4=SS*SS;
constexpr int a[6]={0,0,1,0,1,2},b[6]={1,2,2,3,3,3};
struct B{int l[6],u[6];};
long long nodes,costcuts,psdcuts;
int copies=4, bound=4685, low=45, high=22;
I q(int x){ I p=I(x)*x;return p*(SS-4*p); } // 4*S^4 times the loss
bool cost(const B& x) {
  I L=0,Q[4]={};
  for(int k=0;k<6;k++){
    I z=x.l[k]<=0&&x.u[k]>=0?0:min(q(x.l[k]),q(x.u[k]));
    if(z<0) z=0;
    L+=z;Q[a[k]]+=z;Q[b[k]]+=z;
  }
  return (L+copies*max({Q[0],Q[1],Q[2],Q[3]}))*100000>4*S4*bound;
}
bool checkv(const B& x,const int *v) {
  int64_t z=0;
  for(int i=0;i<4;i++) z+=int64_t(S)*v[i]*v[i];
  for(int k=0;k<6;k++){int64_t p=2LL*v[a[k]]*v[b[k]];z+=p*(p>0?x.u[k]:x.l[k]);}
  return z<0;
}
bool psd(const B& x) {
  // Cheap exact fixed witnesses before the optional floating proposer.
  const int f[][4]={{1,1,1,-1},{2,2,2,-1},{3,3,3,-1},{4,4,4,-1},{1,1,1,1},{2,2,2,1},{3,3,3,1},{4,4,4,1},{1115,1000,1000,-299},{1000,1115,1000,-299},{1000,1000,1115,-299}};
  for(auto& v:f) if(checkv(x,v)) return true;
  double A[4][4]{},V[4][4]{};
  for(int i=0;i<4;i++) A[i][i]=V[i][i]=1;
  for(int k=0;k<6;k++) A[a[k]][b[k]]=A[b[k]][a[k]]=(x.l[k]+x.u[k])/(2.*S);
  for(int i=0;i<30;i++){
   int p=0,j=1;for(int k=0;k<6;k++)if(abs(A[a[k]][b[k]])>abs(A[p][j]))p=a[k],j=b[k];
   if(abs(A[p][j])<1e-12) break;
   double t=.5*atan2(2*A[p][j],A[j][j]-A[p][p]),c=cos(t),s=sin(t);
   for(int k=0;k<4;k++){double r=A[k][p],w=A[k][j];A[k][p]=c*r-s*w;A[k][j]=s*r+c*w;r=V[k][p];w=V[k][j];V[k][p]=c*r-s*w;V[k][j]=s*r+c*w;}
   for(int k=0;k<4;k++){double r=A[p][k],w=A[j][k];A[p][k]=c*r-s*w;A[j][k]=s*r+c*w;}
  }
  int j=0;for(int i=1;i<4;i++)if(A[i][i]<A[j][j])j=i;
  if(A[j][j]>=0) return false;
  int v[4];for(int i=0;i<4;i++){double r=V[i][j];if(!isfinite(r)||abs(r)>1.001) return false;v[i]=int(round(r*10000));}
  return checkv(x,v);
}
bool go(B x){
  nodes++;
  if(cost(x)){costcuts++;return true;}
  if(psd(x)){psdcuts++;return true;}
  int j=0; for(int k=1;k<6;k++) if(x.u[k]-x.l[k]>x.u[j]-x.l[j])j=k;
  if(x.u[j]-x.l[j]<=1){cerr<<"unresolved";for(int k=0;k<6;k++)cerr<<' '<<x.l[k];cerr<<'\n';return false;}
  int lo=x.l[j],hi=x.u[j],mi=(lo+hi)/2;
  x.u[j]=mi;if(!go(x))return false;
  x.l[j]=mi;x.u[j]=hi;return go(x);
}
int main(int argc,char** argv){
 if(argc>=3){copies=atoi(argv[1]);bound=atoi(argv[2]);}
 assert(copies>=0&&copies<=16); low=35;high=36;
 cout<<"copies="<<copies<<" bound="<<bound<<endl;
 const int pat[4][3]={{-1,1,1},{0,0,1},{0,1,1},{1,1,1}};
 for(auto& p:pat){
  if(argc==4&&p[1]==0)continue;B x{};for(int i=0;i<3;i++){x.l[i]=-S/2-300;x.u[i]=-low*S/100;}
  for(int i=0;i<3;i++) {
   x.l[3+i]=p[i]==0?-high*S/100:p[i]>0?low*S/100:-S/2-300;
   x.u[3+i]=p[i]==0?high*S/100:p[i]>0?S/2+300:-low*S/100;
  }
  nodes=costcuts=psdcuts=0;
  if(!go(x))return 1;
  cout<<p[0]<<" "<<p[1]<<" "<<p[2]<<" "<<nodes<<" "<<costcuts<<" "<<psdcuts<<endl;
 }
}

