#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
static constexpr int N=18;
int n;
int delta=157000;const int qlim[]={0,7850,7850,7850,7850,7850,7850,7850,7850,7850,7850,7850,7850,7500,6950,6000,5100}; int hi;bool keep=true;
int rr0(){return n<=10?48:n<=11?49:n<=12?50:n==13?52:54;}

struct Gram{
 signed char a[N][N]{};
 uint64_t h[N]{};
 U f(){ // sign/permutation invariant vertex hash
  int l[N][N]{},r[N][N]{}; 
  for(int i=0;i<n;i++){h[i]=0;for(int j=0;j<n;j++)l[i][j]=a[i][j];}
  for(int t=2;t<=6;t++){
   for(int i=0;i<n;i++)for(int j=0;j<n;j++){
    int b=0;for(int k=0;k<n;k++)b+=l[i][k]*a[k][j];
    r[i][j]=b;
   }
   memcpy(l,r,sizeof l);
   for(int i=0;i<n;i++)h[i]=h[i]*1000003+l[i][i];
  }
  U total=0;
  for(int i=0;i<n;i++){U v=h[i];v^=v>>21;v*=0xb8dacd4321fab987ull;v^=v>>27;total+=v;}
  return total;
 }
 bool same(const Gram&B)const{
  int order[N],p[N],s[N]; iota(order,order+n,0);
  auto rec=[&](auto&&self,int d,int used)->bool{
   if(d==n)return true;
   int idx=-1,best=-1;
   for(int i=d;i<n;i++){
    int r=0;for(int j=0;j<d;j++)if(a[order[i]][order[j]])r++;
    if(r>best){idx=i;best=r;}
   }
   swap(order[idx],order[d]);int i=order[d];
   for(int j=0;j<n;j++)if(!(used>>j&1)&&h[i]==B.h[j]){
    p[i]=j;
    for(int z=1;z>= (best==0?1:-1);z-=2){
     s[i]=z;bool ok=true;
     for(int k=0;k<d;k++){
      int u=order[k];if(a[i][u]!=z*s[u]*B.a[j][p[u]]){ok=false;break;}
     }
     if(ok&&self(self,d+1,used|(1<<j)))return true;
    }
   }
   swap(order[idx],order[d]);return false;
  };
  return rec(rec,0,0);
 }
 // Fraction-free elimination modulo 2^128. Every leading minor
 // is odd and <2^127 in absolute value by Hadamard.
 using W=__uint128_t;
 static W inv(W z){ // z odd: z*z=1 mod 8
   W t=z;for(int i=0;i<6;i++) t*=W(2)-t*z;
   return t;
 }

 // Modes ±1 count negative eigenvalues of ±B+rI; mode zero
 // counts negative eigenvalues of (4.8+r)I-(B∘B-.8J).
 int inertia(int mode,int p,int q,int cap,int C[N][N]=nullptr){
   W m[N][N];
   for(int i=0;i<n;i++)for(int j=i;j<n;j++){
     int v=a[i][j];
     m[i][j]= (mode==0 ? (p+24*q/5)*(i==j)-q*v*v+4*q/5 : (q*v+(C?C[i][j]:0))*mode+p*(i==j));
   }
   W previous=1; int neg=0;
   for(int i=0;i<n;i++){
    W pivot=m[i][i];
    if((pivot&1)==0)abort();
    if(((pivot^previous)>>127)&& ++neg>cap)return neg;
    W multiplier=inv(previous);
    for(int j=i+1;j<n;j++)for(int k=j;k<n;k++)
       m[j][k]=(pivot*m[j][k]-m[i][j]*m[i][k])*multiplier;
    previous=pivot;
   }
   return neg;
 }

 // 43.2 * Q * k(k-1) /240 ; Q in units 1/100000
 int Qlim(){ return qlim[n]; }
 bool fails(int x,int q){
  return 342000000LL*x>8LL*rr0()*Qlim()*n*(n-1)*q*q;
 }
 bool filter(){
   int q=32,p=1;while(!fails(p*p,q))p+=2;
   return !inertia(1,p,q,0) && (n<=5||inertia(-1,p,q,5)<=5)&&!inertia(0,111,50,0);
 }
 // eigenvectors for *proposals*; only integer consequences used
 void jac(double m[N][N],double p[N][N]){
   for(int i=0;i<n;i++)for(int j=0;j<n;j++)p[i][j]=i==j;
   for(int it=0;it<10;it++){
    bool any=false;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(fabs(m[i][j])>1e-9){
     any=true;
     double tau=(m[j][j]-m[i][i])/(2*m[i][j]);
     double t=copysign(1.,tau)/(abs(tau)+sqrt(1+tau*tau));
     double c=1/sqrt(1+t*t),s=t*c;
     m[i][i]-=t*m[i][j];m[j][j]+=t*m[i][j];m[i][j]=m[j][i]=0;
     for(int k=0;k<n;k++){
       double x=p[k][i],y=p[k][j];p[k][i]=c*x-s*y;p[k][j]=s*x+c*y;
     }
     for(int k=0;k<n;k++)if(k!=i&&k!=j){
       double x=m[i][k],y=m[j][k];m[k][i]=m[i][k]=c*x-s*y;m[k][j]=m[j][k]=s*x+c*y;
     }
    }
    if(!any)break;
   }
 }
 int lq=0;bool Rfail(){
  lq=0;if(n<6)return false;
  double m[N][N],p[N][N],E[N];int C[N][N]={};
  int q=n<=14?64:32;
  for(int it=0;it<3;it++){
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)m[i][j]=a[i][j]+C[i][j]*1./q;
    jac(m,p);
    double approx=0; int tot=0;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)tot+=C[i][j]*C[i][j];
    for(int i=0;i<n;i++)E[i]=m[i][i];
    sort(E,E+n);
    for(int i=0;i<n;i++)if(E[i]<0||i<n-5)approx+=E[i]*E[i];
    if(approx*q*q-tot>0){
      int x=-tot;
      for(int z=1;z<=95;z+=2){
       int c=inertia(1,z,q,n,C)+max(0,inertia(-1,z,q,n,C)-5);
       if(!c)break;
       x+=c*(z==1?1:4*(z-1));
       if(fails(x,q))return true;if(x>0)lq=max(lq,int(3420000000LL*x/(8LL*rr0()*q*q*n*(n-1))));
      }
    }
    if(it<2) for(int i=0;i<n;i++)for(int j=i;j<n;j++)if(a[i][j]){
     double v=0;
     for(int l=0;l<n;l++)if(m[l][l]<=E[n-6]+1e-8||m[l][l]<0)v+=p[i][l]*p[j][l]*m[l][l];
     C[i][j]=C[j][i]=clamp(2*int(round(v*q/2)),-5*q/8,5*q/8);
    }
  }
  return false;
 }

// Universal tangent. mode=d 14 for traceless or 15 augmented.
using I=__int128_t;
bool pressure(int q,int dim=0){
 double m[N][N],p[N][N],e[N];
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)m[i][j]=a[i][j]*a[i][j]*.25-1./7;
 jac(m,p);
 for(int i=0;i<n;i++)e[i]=m[i][i];
 sort(e,e+n,greater<>());
 int z=0;
 int q0=n<=13?154:n<=14?112:70;
 for(int i=0;i<n;i++){
    bool top=e[i]>1.2105;
    if(!top && !(i<n-6&&e[i]<1.1745))continue;
    int a0=2*int(floor(e[i]*(2*q0)-.5))+1;
    int t=clamp(a0+(top?0:2),2*q0+1,(34*q0/5-1)|1);
    int d=top?10000*t-12105*4*q0:11745*4*q0-10000*t;
    if(d>0&&(shifted(t,q0)>i)==top) z+=int(1LL*d*d/(1600LL*q0*q0));
 }
 int b=max(q,lq);
 auto fail=[&](int w)->bool{
  if(2*w>delta)return true;
  I a0=200LL*(19-n)*1000000, b0=1LL*rr0()*rr0()*w*w;
  I x=a0*(z-delta+2*w)-b0;
  return x>0 && x*x>4*b0*(delta-2*w)*a0;
 };
 if(fail(b))return true;
 int l=b,r=delta/2+1;
 while(l+1<r){int w=(l+r)/2;if(fail(w))r=w;else l=w;}
 if(keep)hi=max(hi,l);
 return false;
}
// inertia for pI-q (B o B -4/7 J), even q divisible by 7, odd p.
int shifted(int p,int q){
 W m[N][N];
 for(int i=0;i<n;i++)for(int j=i;j<n;j++)m[i][j]=p*(i==j)-q*a[i][j]*a[i][j]+4*q/7;
 W previous=1; int neg=0;
 for(int i=0;i<n;i++){
  W pivot=m[i][i];assert(pivot&1);
  if((pivot^previous)>>127)++neg;
  W multiplier=inv(previous);
  for(int j=i+1;j<n;j++)for(int k=j;k<n;k++)
   m[j][k]=(pivot*m[j][k]-m[i][j]*m[i][k])*multiplier;
  previous=pivot;
 }
 return neg;
}
bool bad(int q){return pressure(q);}
bool pass(int q){
 if(!filter()||Rfail()||bad(q))return false;return true;
}
int badtriangle(){
 int S[6000],r=0,T[10]={14500,23300,31200,39000,46500,54500,62450,70000,77500,78500},m=19-n,q=T[m];
 for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(a[i][j])for(int k=0;k<j;k++)
 if(a[i][j]*a[i][k]*a[j][k]==-1){
  for(int l=0;l<n;l++)if(a[i][l]!=a[i][j]*a[j][l]+a[i][k]*a[k][l]){
   if(abs(a[i][l])+abs(a[j][l])+abs(a[k][l])!=1)return 0;
   int b=(1<<i)|(1<<j)|(1<<k)|(1<<l);
   for(int h=0;h<r;h++)if(__builtin_popcount(S[h]&b)<=2){
     int w=m-(__builtin_popcount(S[h]&b)==2);
     q=max(q,T[w/2]+T[(w+1)/2]);if(q>=10*qlim[n])return 0;
     for(int k=0;k<h;k++)if((S[k]&(S[h]|b))==(S[h]&b)){
        w=m-2;
        q=max(q,T[w/3]+T[(w+1)/3]+T[(w+2)/3]);if(q>=10*qlim[n])return 0;
     }
   }
   S[r++]=b;
  }
 }
 return r?q:0;
}
};
vector<Gram>old(1),nw;
unordered_map<U,vector<int>> H;
vector<pair<Gram,int>> previous,fwd;
int weak(){
 int ct=0,d=n-1,q=n==11?77500:n==12?70000:n==13?62450:n==14?54500:46500,base=q,test=0,sg=0;keep=false;
 n--;
 for(unsigned idx=0;idx<old.size()+previous.size();idx++){
  bool past=idx>=old.size();
  auto&m=past?previous[idx-old.size()].first:old[idx];q=past?previous[idx-old.size()].second:base;
  if(m.bad(q))continue; ++test;
  n++;auto&a=m.a; a[d][d]=2;
  for(int mask=!past;mask<(1<<d);mask++){
   for(int i=0;i<d;i++)a[d][i]=a[i][d]=(mask>>i&1);
   int temp=m.lq;m.lq=q;bool skip=m.bad(q);m.lq=temp;
   if(skip)continue;++sg;
   int low=mask&-mask;
   for(int signs=mask^low;;signs=(signs-1)&(mask^low)){
    for(int i=0;i<d;i++)if(mask>>i&1)a[d][i]=a[i][d]=1-2*(signs>>i&1);
    temp=m.lq;
    int v=m.badtriangle();keep=true;
    if(v && m.pass(max(v,q))){
     ct++;fwd.push_back({m,max(v,q)});
     if(ct<=3){cout<<"weak block ";for(int i=0;i<n;i++)for(int j=0;j<i;j++)cout<<int(a[i][j])+1;cout<<endl;}
    }
    keep=false;m.lq=temp;
    if(!signs)break;
   }
  }
  n--;
 }
 n++;keep=true;previous.swap(fwd);fwd.clear();cout<<"weak "<<n<<" "<<test<<" "<<sg<<" "<<ct<<" "<<hi<<endl;return ct;
}
int main(int argc,char**argv){assert(delta==157000);;
 for(n=1;n<=15;n++){
  hi=0;int w=n>=11?weak():0;
  int d=n-1;long long nn=0,kept=0;
  for(auto&m:old){
   auto&a=m.a;a[d][d]=2;
   vector<array<int,4>> tri[N];
   for(int i=0;i<d;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)
    if(a[i][j]*a[i][k]*a[j][k]==-1)tri[i].push_back({j,k,a[i][j],a[i][k]});
   auto add=[&](){
    nn++;if(!m.filter())return; kept++; U h=m.f();auto&ls=H[h];
    for(int x:ls)if(m.same(nw[x]))return;
    ls.push_back(nw.size());nw.push_back(m);
   };
   auto go=[&](auto&&self,int i,int have)->void{
    if(i==d){add();return;}
    for(int v=have?-1:0;v<=1;v++){
     bool ok=true;
     for(auto&[j,k,s,t]:tri[i])if(v!=s*a[d][j]+t*a[d][k]){ok=false;break;}
     if(!ok)continue;
     a[d][i]=a[i][d]=v;
     if(v)for(int j=0;j<i;j++)if(v*a[d][j]*a[i][j]==-1){
      for(int k=0;k<d;k++){
       int y=v*a[i][k]+a[d][j]*a[j][k];
       if(y>1||y<-1||(k<=i&&a[d][k]!=y)){ok=false;break;}
       a[d][k]=a[k][d]=y;
      }
      if(ok){
       for(int p=i+1;p<d&&ok;p++){
        for(int q=0;q<p&&ok;q++)if(a[d][p]*a[d][q]*a[p][q]==-1){
         for(int k=0;k<d;k++)if(a[d][k]!=a[d][p]*a[p][k]+a[d][q]*a[q][k]){ok=false;break;}
        }
       }
       if(ok)add();
      }
      ok=false;break;
     }
     if(ok)self(self,i+1,have||v);
    }
   };
   go(go,0,0);
  }


  size_t all=nw.size();int blocked=0;
  nw.erase(remove_if(nw.begin(),nw.end(),[&](Gram&m){
   if(m.Rfail())return true;
   if(m.bad(0))return true;
      return false;
  }),nw.end());
  cout<<n<<" "<<nn<<" "<<kept<<" "<<all<<" "<<nw.size()<<" "<<hi<<" "<<w<<" "<<clock()*1./CLOCKS_PER_SEC<<endl;
  if(n>=12&&hi>=10*qlim[n+1]){cerr<<"Unresolved bound "<<n<<endl;return 2;}
  old.swap(nw);nw.clear();H.clear();
 }
 return old.empty()&&previous.empty()?0:1;
}

