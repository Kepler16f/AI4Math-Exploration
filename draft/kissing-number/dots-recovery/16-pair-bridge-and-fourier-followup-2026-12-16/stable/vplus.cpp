#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
static constexpr int N=18;
int n;
int delta=117060;const int qlim[]={0,5853,5853,5853,5853,5853,5853,5853,5853,5853,5853,5853,5853,5100,3730,2540};
int rr0(){return n<=10?48:n==11?50:n==12?54:n==14?56:57;}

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
  return 240000000LL*x>8LL*rr0()*Qlim()*n*(n-1)*q*q;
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
       if(fails(x,q))return true;if(x>0)lq=max(lq,int(2400000000LL*x/(8LL*rr0()*q*q*n*(n-1))));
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
bool pressure(int q,int dim){
 double m[N][N],p[N][N],sh=0;int c=(dim==14?28:20);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)m[i][j]=a[i][j]*a[i][j]-c/35.-(167./35)*(i==j);
 jac(m,p);
 for(int it=0;it<20;it++){
  double s=0;for(int i=0;i<n;i++)s+=max(0.,m[i][i]+sh);sh=s/dim;
 }
 int W[N][N];for(int k=0;k<n;k++)for(int i=0;i<n;i++)W[k][i]=clamp(int(round(1000*sqrt(max(0.,m[k][k]+sh))*p[i][k])),-2500,2500);
 const I L=1000000;
 I tr=0,t=0,s=0,la=0,rr[N]={};for(int i=0;i<n;i++)for(int j=0;j<n;j++){
  I v=0;for(int k=0;k<n;k++)v+=W[k][i]*W[k][j];
  if(i==j)tr+=v;else {rr[i]=max(rr[i],(a[i][j]?v:-v));la=max(la,rr[i]);}
  s+=v*(35*a[i][j]*a[j][i]-c-167*(i==j));t+=v*v;
 }
 I cost=la*n*(n-1);
 if(n>=10)for(int j=0;j<n;j++){
   I x=0;for(int i=0;i<n;i++)x+=max(I(0),rr[i]-rr[j]);
   cost=min(cost,rr[j]*n*(n-1)+(120*x+16-n)/(17-n));
   cost=min(cost,max(240*rr[j],(120*x+15-n)/(16-n)));
 }
 const I Den=16*dim*35*100*L*L;
 for(int h=10;h>=0;--h){
  if(7*h*tr>334*dim*L)continue;
  // w=2-la * h/10 * 5.4 * n(n-1)/240 /10^6, denominator 24000*L
  I w=48000*L-rr0()*h*cost;if(w<0)continue;
  I x=20*h*dim*s*L-35*h*h*(dim*t-tr*tr);
  I b=max((I)q,(I)lq);
  // D+2Q >= x/Den + w/(24000*L) * b/10^6  (lq and q both in millionths)
  // Den divisible by L*L, multiply inequality by 24000*Den
  if(24000*x+w*b*(Den/(L*L))>24000LL*delta*Den/L)return true;
 }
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
bool bad(int q){return pressure(q,14)||pressure(q,15);}
bool pass(int q){
 if(!filter()||Rfail()||bad(q))return false;return true;
}
int badtriangle(){
 // Return a Q floor for admissible exceptional extensions; 0 rejects them.
 int S[6000],r=0,d=n-1;int bound=n==11?54500:n==12?46500:n==13?39000:n==14?31200:23300;
 for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(a[i][j])for(int k=0;k<j;k++)
 if(a[i][j]*a[i][k]*a[j][k]==-1){
  for(int l=0;l<n;l++)if(a[i][l]!=a[i][j]*a[j][l]+a[i][k]*a[k][l]){
   if(abs(a[i][l])+abs(a[j][l])+abs(a[k][l])!=1)return false;
   int b=(1<<i)|(1<<j)|(1<<k)|(1<<l);
   for(int h=0;h<r;h++)if(__builtin_popcount(S[h]&b)<=2){
     if(n!=12&&n!=13)return 0;
     if(__builtin_popcount(S[h]&b)<=1)return 0;
     bound=max(bound,n==12?54500:46600);
     for(int k=0;k<h;k++)if((S[k]&(S[h]|b))==(S[h]&b))return 0;
   }
   S[r++]=b;
  }
 }
 return r?bound:0;
}
};
vector<Gram>old(1),nw;
unordered_map<U,vector<int>> H;
vector<Gram> prevx,nextx;
int weak(){
 int ct=0,d=n-1,q=n==11?54500:n==12?46500:n==13?39000:n==14?31200:23300;
 n--;
 int floor0=q, passed=0;
 for(int pass=0;pass<2;pass++)for(auto&m:pass?prevx:old){
  q=pass?(n==11?54500:46500):floor0;
  if(m.bad(q))continue;
  n++;auto&a=m.a; a[d][d]=2;
  for(int mask=!pass;mask<(1<<d);mask++){
   for(int i=0;i<d;i++)a[d][i]=a[i][d]=(mask>>i&1);
   int temp=m.lq;m.lq=q;bool skip=m.bad(q);m.lq=temp;
   if(skip)continue;
   int low=mask&-mask;
   for(int signs=mask^low;;signs=(signs-1)&(mask^low)){
    for(int i=0;i<d;i++)if(mask>>i&1)a[d][i]=a[i][d]=1-2*(signs>>i&1);
    temp=m.lq;
    int beta=m.badtriangle(); if(beta && m.pass(max(q,beta))){
     if(n==11 || (n==12&&(m.bad(51000)||m.shifted(337,84)<2))){if(!pass){nextx.push_back(m);passed++;}m.lq=temp;if(!signs)break;continue;}
     ct++;
     if(ct<=100){cout<<"weak block ";for(int i=0;i<n;i++)for(int j=0;j<i;j++)cout<<int(a[i][j])+1;cout<<endl;}
    }
    m.lq=temp;
    if(!signs)break;
   }
  }
  n--;
 }
 n++;prevx.swap(nextx);nextx.clear();cout<<"forward "<<n<<" "<<passed<<endl;return ct;
}
int main(int argc,char**argv){assert(delta==117060);
 for(n=1;n<=15;n++){
  int w=(n>=11)?weak():0;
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
   int oldblock=blocked;
   if(n==12&&!m.bad(51000)&&m.shifted(337,84)>=2)blocked++;
   if(n==13&&!m.bad(37300)&&!(m.shifted(617,154)<3&&(m.shifted(855,154)>0||(m.shifted(775,140)>0&&m.shifted(783,154)>=2))))blocked++;
   if(n==14&&!m.bad(25400))blocked++;
   if(n==15)blocked++;
   if(blocked>oldblock){cout<<"FAIL "<<n<<" "<<m.lq<<" "; for(int i=0;i<n;i++)for(int j=0;j<i;j++)cout<<int(m.a[i][j])+1; cout<<endl;}
   return false;
  }),nw.end());
  cout<<n<<" "<<nn<<" "<<kept<<" "<<all<<" "<<nw.size()<<" "<<blocked<<" "<<w<<" "<<clock()*1./CLOCKS_PER_SEC<<endl;
  if(blocked||w){cerr<<"Unresolved "<<n<<endl;return 2;}
  old.swap(nw);nw.clear();H.clear();
 }
 return old.empty()?0:1;
}

