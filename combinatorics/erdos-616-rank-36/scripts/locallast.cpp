// Rank 36 search, adapted from Blake Stone rank 31 checker, C++17.
// Upstream: https://github.com/blakestone-x/math/blob/b8ae5f522b0b09efde8330a20f97182941fa734c/Erdos-616-rank-31/check.cpp
// No input data, event stream or hard-coded trace list is used.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
#include <utility>
using namespace std;

using A = array<int,16>;          // membership masks of a labeled quartet
using Row = array<int,64>;        // joint intersections for up to six labels
using Triangle = array<int,4>;    // sorted pair sizes, then triple size
using Label = vector<int>;        // powers of two
using Table = vector<vector<int>>;
constexpr int r=36;
int paircap=11;

unordered_set<string> live;

set<Triangle> faces;

void require(bool b) {
    if (!b) {
        cerr << "Unsuccessful proof attempt.\n";
        exit(1);
    }
}
int pop(int s) { return s ? 1+pop(s&(s-1)) : 0; }

// Zeta transform of the cells, with the sign reversed for inversion.
A transform(A a,int sign=1) {
    for (int b:{1,2,4,8})
        for (int i=0;i<16;i++) if (!(i&b)) a[i]+=sign*a[i+b];
    return a;
}

// Read all nontrivial proper intersections in mask order.
vector<int> indices(const Label& p) {
    vector<int> z;
    for (int i=1;i+1<(1<<p.size());i++) if (pop(i)>=2) {
        int h=0;
        for (size_t j=0;j<p.size();j++) if ((1<<j)&i) h+=p[j];
        z.push_back(h);
    }
    return z;
}
Table permutations(Label p) {
    Table ans;
    do { ans.push_back(indices(p)); } while(next_permutation(p.begin(),p.end()));
    return ans;
}
template<class Array> string code(const Array& s,const vector<int>& pos) {
    string z;
    z.reserve(pos.size());
    for (int j:pos) z.push_back(char(s[j]));
    return z;
}
const auto perm4=permutations({1,2,4,8});
vector<int> project[64];

Triangle face(int a,int b,int c,int t) {
    Triangle f{a,b,c,t};
    sort(f.begin(),f.begin()+3);
    return f;
}
bool basic(Triangle f) {
    for(int i=0;i<3;++i)if(f[i]>paircap && f[i]!=36)return false;
    return !(f[0]==8 && f[1]+f[2] < 7+2*f[3]) && f[0]>=8 && f[3]>=1 && (f[3]>7 ||
        (f[1]+f[2]<=15+f[3] && f[0]+f[1]+f[2]<=26+f[3]));
}
void refresh() {
    // Every face of a live quartet occurs as its first three labels
    // under some permutation. Use masks 3,5,6,7.
    faces.clear();
    for (const string& s:live) faces.insert(face(s[0],s[1],s[2],s[3]));
}
bool small(int a,int b,int c,int t) {
    if (t>=8) return basic(face(a,b,c,t));
    return faces.count(face(a,b,c,t));
}

// Enumerate the intersection sizes themselves, in descending mask order.
// At a pair its two incident triple intersections are already fixed.
void bases(A& x,int i,int repeat) {
    if (repeat>38) return;
    if (!i) {
        for (int u:{1,2,4,8}) {
            int j=15-u;
            int a=j&-j, b=(j-a)&(a-j), c=j-a-b;
            if (!basic(face(x[a+b],x[a+c],x[b+c],x[j]))) return;
        }
        A cells=transform(x,-1);
        if (*min_element(cells.begin()+1,cells.end())>=0)
            live.insert(code(x,perm4.front()));
    } else if (pop(i)==1) {
        x[i]=r;
        bases(x,i-1,repeat);
    } else if (pop(i)==3) {
        for (x[i]=1;x[i]<=7;x[i]++) bases(x,i-1,repeat+2*x[i]);
    } else {
        int a=(15-i)&(i-15);
        int start=x[i+a]+x[15-a];
        for (x[i]=max(start,8);x[i]<=r && repeat+x[i]-start<=38;x[i]++)
            bases(x,i-1,repeat+x[i]-start);
    }
}


template<class Z> bool satfour(const Z& z,int a,int b,int c,int d){
  for(int x:{a,b,c,d})for(int y:{a,b,c,d})if(x<y&&z[x+y]==8){
    int r=0,e=0;
    for(int w:{a,b,c,d})if(w!=x && w!=y){if(!r)r=w;else e=w;}
    if(z[r+e]!=8){
     if(z[e+x+y]==1&&z[r+x]+z[r+y]-2*z[r+x+y]==7)return false;
     if(z[r+x+y]==1&&z[e+x]+z[e+y]-2*z[e+x+y]==7)return false;
    }
    if(z[r+x]+z[r+y]-2*z[r+x+y]==7&&z[x+e+r]+z[y+e+r]==2*z[x+y+e+r]&&z[e+r]!=8)return false;
    if(z[e+x]+z[e+y]-2*z[e+x+y]==7&&z[x+e+r]+z[y+e+r]==2*z[x+y+e+r]&&z[e+r]!=8)return false;
  }
  return true;
}
template<class Z> bool satfive(const Z& z,int a,int b,int c,int d,int e){
 for(int x:{a,b,c,d,e})for(int y:{a,b,c,d,e})if(x<y&&z[x+y]==8){
  for(int r:{a,b,c,d,e})if(r!=x&&r!=y&&z[x+r]+z[y+r]-2*z[x+y+r]==7){
   int j=0,k=0;for(int w:{a,b,c,d,e})if(w!=x && w!=y&&w!=r){if(!j)j=w;else k=w;}
   if(z[x+y+j]==1&&z[x+y+k]==1&&z[x+y+j+k]==0){
    if(z[r+j+k]<4||z[r+j+k]>5||z[j+k]-z[r+j+k]<4||z[j+k]-z[r+j+k]>5)return false;
   }
   if(z[x+r+j]+z[y+r+j]==2*z[x+y+r+j]&&z[x+y+k]==1){
    if(z[j+k]!=8||z[r+j+k]!=1)return false;
   }
   if(z[x+r+k]+z[y+r+k]==2*z[x+y+r+k]&&z[x+y+j]==1){
    if(z[j+k]!=8||z[r+j+k]!=1)return false;
   }
  }
 }
 return true;
}
struct Candidate {
    A take;       // cell 0 stores the number outside the quartet
    A meet;

};
struct Case {
    A cells,base;
    vector<Candidate> list;
    explicit Case(A t):cells(t),base(transform(t)) {
        A h{};
        extensions(h,14,r);
    }
    // Enumerate the next edge by prescribing its intersection sizes
    // in descending mask order and recovering the underlying cells.
    void extensions(A& h,int i,int remaining) {
        if (!i) {
            if (h[7] && h[11] && h[13] && h[14]) return;
            h[0]=r;
            A d=transform(h,-1);
            require(d[0]==remaining);
            Candidate c{d,h};
            if (present(c)) list.push_back(c);
            return;
        }
        int forced=0;
        for (int j=i+1;j<=14;j++) if ((i&j)==i)
            forced+=(pop(j)-pop(i)==1 ? 1:-1)*h[j];
        const int lower=(pop(i)==1 ? 8:pop(i)==2 ? 1:0);
        for (int n=max(0,lower-forced);n<=min(cells[i],remaining);n++) {
            h[i]=forced+n;
            if (pop(i)==1) {
                bool ok=true;
                for (int j=2*i;j<=8;j*=2)
                    if (!small(base[i+j],h[i],h[j],h[i+j])) ok=false;
                if (!ok) continue;
            }
            extensions(h,i-1,remaining-n);
        }
    }
    Row joined(const Candidate& x) const {
        Row z{};
        copy(base.begin(),base.end(),z.begin());
        copy(x.meet.begin(),x.meet.end(),z.begin()+16);
        return z;
    }
    bool present(const Candidate& x) const {
        Row z=joined(x);
        if(!satfive(z,1,2,4,8,16))return false;
        for(auto i:{1,2,4,8})for(int j=1;j<i;j*=2)for(int k=1;k<j;k*=2)if(!satfour(z,i,j,k,16))return false;

        for (int i:{1,2,4,8}) {
            int mask=31-i;
            if (!z[mask] && !live.count(code(z,project[mask]))) return false;
            for (int j=1;j<i;j*=2)
                if (!small(base[i+j],x.meet[i],x.meet[j],x.meet[i+j])) return false;
        }
        return true;
    }
};
A tight(int i,int j) {
    return A{0,14+i,14+j,6,21,7-i,7-j,1,21,7-i,7-j,1,0,i,j,0};
}
void init(){
 for (int i=1;i<64;i++) {
        Label p;
        for (int j=1;j<=32;j*=2) if (i&j) p.push_back(j);
        project[i]=indices(p);
    }
    A x{};
    bases(x,14,0);
    refresh();
    cout<<"Initial labeled quartets = "<<live.size()<<endl;
}
// Depth never exceeds eight labels. Even the whole union fits in one byte.
using Cell=array<unsigned char,512>;
int rootcap=200,maxs=60,trialcount=4,range=1;
long long budget=10000000,steps=0;
unsigned char facecheck[37][37][37][37];
void masks(){
 for(int a=8;a<=36;a++)for(int b=8;b<=36;b++)for(int t=1;t<=36;t++)for(int c=8;c<=36;c++)
  facecheck[a][b][t][c]=small(a,b,c,t);
}
int width,limit,root_index;
int level(int n){return n==1?0:level(n/2)+1;}
long long calls[12],work[12];
struct Request {
 Cell ban{};
 vector<Cell> options;
};
struct Node {
 int n;
 Cell c{},z{};
 vector<Request> requests;
 void init(){
  z=c;
  for(int b=1;b<n;b*=2)
   for(int j=0;j<n;j++)if(!(j&b))z[j]+=z[j+b];
 }
 // A possible edge G in a child of this node intersects both new labels.
 // a is the inclusion transform of the counts in the new edge.
 bool possible(const Cell& y)const{
  int b=n/2;
  Cell a=y;
  for(int d=1;d<n;d*=2)
   for(int j=0;j<n;j++)if(!(j&d))a[j]+=a[j+d];
  if(a[b]<8)return false;
  Cell zz=z;copy(a.begin(),a.begin()+n,zz.begin()+n);
  for(int i=1;i<b;i*=2){
    if(!facecheck[a[i]][z[i+b]][a[b+i]][a[b]])return false;
    for(int j=1;j<i;j*=2){
      if(!satfour(zz,i,j,b,n))return false;
      for(int k=1;k<j;k*=2)if(!satfive(zz,i,j,k,b,n))return false;
      if(!a[b+i+j]){
       int s[]={z[i+j],z[j+b],z[i+b],z[i+j+b],a[j],a[i],a[i+j],a[b],a[j+b],a[i+b]};
       string t;for(int d:s)t+=char(d);
       if(!live.count(t))return false;
      }
    }
  }
  return true;
 }
 // The proposed edge takes u[j] points from parent cell j. Split
 // that many between j and j+b, excluding the refined ban. At j=0
 // there is no upper bound on available points outside the union.
 void split(const Cell& u,Request& out,Cell& v,int j,int rem){
  int b=n/2;
  if(j<0){
   work[level(n)]++;
   if(rem<=0 && possible(v))out.options.push_back(v);
   return;
  }
  while(j>0&&!u[j]){v[j]=v[j+b]=0;j--;}
  int lo=j?max(0,u[j]+out.ban[j]-c[j]):max(0,rem);
  int hi=min((int)u[j],c[j+b]-out.ban[j+b]);
  if(j==0){
    if(lo>hi)return;
    int inside=8-rem;
    for(int i=1;i<b;i*=2){
       int p=0,t=0;
       for(int k=i;k<b;k=(k+1)|i){p+=u[k];t+=v[k+b];}
       if(t==0)return;
       if(t<=7){
         hi=min(hi,15+t-max(p,(int)z[b+i])-inside);
         if(hi<lo)return;
       }
    }
  }
  for(int s=lo;s<=hi;s++){
   v[j+b]=s;v[j]=u[j]-s;
   split(u,out,v,j-1,rem-s);
   if((int)out.options.size()>maxs || (level(n)==limit-1&&!out.options.empty()))break;
  }
 }
 // At the terminal depth a single possible answer lets us drop the request.
 // Every feasible refinement of an avoided seven-set is a demand.
 // If a list grows beyond maxs, ignore this demand altogether. No
 // partially generated list is used to deduce a contradiction.
 bool derive(const Request& r,Cell& t,int j){
  int b=n/2;
  while(j<b&&!r.ban[j])j++;
  if(j==b){
    for(int i=1;i<n;i*=2){
     bool hit=false; for(int j=1;j<n;j++)if(t[j]&&(j&i))hit=true;
     if(!hit)return true;
    }
    Request next;
    next.ban=t;
    Cell v{};
    for(auto& u:r.options){
     split(u,next,v,b-1,8);
     if((int)next.options.size()>maxs || (level(n)==limit-1&&!next.options.empty()))return true;
    }
    if(next.options.empty())return false;
    requests.push_back(move(next));
    return true;
  }
  for(int x=max(0,r.ban[j]-c[j]);x<=min(c[j+b],r.ban[j]);x++){
   t[j+b]=x;t[j]=r.ban[j]-x;
   if(!derive(r,t,j+1))return false;
  }
  t[j]=t[j+b]=0;
  return true;
 }
 // Fix one candidate as the next edge and refine every demand.
 bool trial(const Cell& e)const{
  Node t;t.n=2*n;
  for(int i=0;i<n;i++){t.c[i+n]=e[i];t.c[i]=i?c[i]-e[i]:0;}
  t.init();
  Cell w{};
  for(auto& r:requests)if(!t.derive(r,w,1))return false;
  return t.run();
 }
 // True is inconclusive, false is a proof of impossibility.
 bool run(){
   int d=level(n);
   calls[d]++;if(++steps>budget)return true;
   if(requests.empty())return true;
   stable_sort(requests.begin(),requests.end(),[](auto& a,auto& b){return a.options.size()<b.options.size();});
   if(int(requests.size())>width)requests.resize(width);
   if(d==4){
     require(root_index<int(requests.size()));
     cout<<"  Root request with "<<requests[root_index].options.size()<<" possible witnesses (by trace), masks";
     for(int j=1;j<15;j++)for(int k=0;k<requests[root_index].ban[j];k++)cout<<" "<<j;
     cout<<endl;
   }
   if(d==limit-1)return true;
   map<Cell,bool> seen;
   // At the root test a range of requests. Below the root try up to
   // trialcount short lists. One completely refuted list suffices.
   int first=d==4?root_index:0;
   for(int j=first;j<(int)requests.size()&&j<(d==4?first+range:trialcount);j++){
    auto& r=requests[j];bool yes=false;

    for(auto& e:r.options){
      auto it=seen.find(e);
      if(it==seen.end())it=seen.emplace(e,trial(e)).first;

      if(it->second){yes=true;break;}
    }
    if(!yes){if(d==4)cout<<"  Refuted root request #"<<j<<" (zero based), all "<<r.options.size()<<" traces."<<endl;return false;}
   }
   return true;
 }
 void ban(const Case& q,Cell& w,int j,int left){
   if(!left){
     bool ok=false;
     for(int h:{7,11,13,14})if(w[h]==c[h])ok=true;
     if(!ok)return;
     Request r;r.ban=w;
     for(auto& f:q.list){
      bool y=true;
      for(int k=1;k<15;k++)if(f.take[k]+w[k]>c[k]){y=false;break;}
      if(y){
       Cell v{};copy(f.take.begin(),f.take.end(),v.begin());
       r.options.push_back(v);
       if((int)r.options.size()>rootcap)return;
      }
     }
     requests.push_back(move(r));
     if(int(requests.size())>2*width){
       stable_sort(requests.begin(),requests.end(),[](auto& a,auto& b){return a.options.size()<b.options.size();});requests.resize(width);
     }
     return;
   }
   for(int k=j;k<15;k++)if(pop(k)>1&&w[k]<c[k]){
     w[k]++;ban(q,w,k,left-1);w[k]--;
   }
 }
};
void eliminate(A t){auto u=transform(t);for(auto& p:perm4)live.erase(code(u,p));refresh();}

bool exclude_type(int a,int b,int w=115,int tc=3,int m=400,int nreq=16,int bs=3000){
   masks(); auto s=tight(a,b);
   require(live.count(code(transform(s),perm4[0])));
   cout<<a<<","<<b<<": "<<flush;
   Case q(s);
   cout<<q.list.size()<<" fifth traces"<<endl;
   width=w;rootcap=1400;maxs=m;limit=9;trialcount=tc;root_index=0;range=nreq;steps=0;budget=bs;
   Node n; n.n=16; copy(s.begin(),s.end(),n.c.begin()); n.init();
   Cell ban{}; n.ban(q,ban,1,7);
   if(n.run()){cout<<"Inconclusive after "<<steps<<" nodes."<<endl;return false;}
   cout<<"Excluded after "<<steps<<" nodes."<<endl; eliminate(s);return true;
}


int main(){
 paircap=11; init();
 // At cap 11 the only prior excluded companion type not already
 // ruled out by the cap/imbalance bound is (5,6).
 eliminate(tight(5,6));
 require(exclude_type(4,5));
 require(exclude_type(5,5));
 cout<<"Both remaining nonminimum companion types refuted."<<endl;
}
