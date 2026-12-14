// Independent checker for rank-36 local exclusion trees (C++17).
// No search policy, no cutoffs, no inherited candidate lists.
// All scalar counts use int; each ban is verified directly at its own node.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using V = vector<int>;
using T = array<int,4>;
using L = vector<V>;
int top, spread, visits, line_no;
bool saturation;
set<int> eliminated; // 10*smaller + larger, for opposite wing sizes only
map<V,L> rootcache;
map<T,bool> facecache;
void demand(bool b,const string& why) {
    if(!b) throw runtime_error("line "+to_string(line_no)+": "+why);
}
int sum(const V& v) {return accumulate(v.begin(),v.end(),0);}
V totals(const V& counts) {
    V z(counts.size());
    for(int m=1;m<(int)counts.size();m++) if(counts[m])
        for(int s=m;s;s=(s-1)&m) z[s]+=counts[m];
    return z;
}
V add(const V& cells,const V& w) {
    int n=cells.size(); V out(2*n);
    for(int m=0;m<n;m++) {
        out[m+n]=w[m]; if(m) out[m]=cells[m]-w[m];
        demand(out[m]>=0&&w[m]>=0,"cell capacity");
    }
    demand(sum(w)==36,"not 36 points");
    return out;
}
bool tri(int p,int q,int s,int t) {
    if(t<1) return false;
    for(int v:{p,q,s}) if(v<8||(v>top&&v!=36)) return false;
    for(int v:{p,q,s}) {
        int other=p+q+s-v;
        if(v==8 && other-2*t<spread) return false;
        if(t<=7 && other>15+t) return false;
    }
    return true;
}
// For an empty quartet, p(i,j) are pair sizes, u[i] the triple omitting i.
// Any earlier tight exclusion can be recognized in any of the six pair directions.
bool emptyQ(const int p[4][4],const int u[4]) {
    int rep=0;
    for(int i=0;i<4;i++) {
        if(u[i]<1||u[i]>7)return false;
        rep-=u[i];
        for(int j=0;j<i;j++)rep+=p[i][j];
    }
    if(rep>38)return false;
    for(int i=0;i<4;i++) for(int j=0;j<i;j++) if(p[i][j]==8) {
        int ij=15-(1<<i)-(1<<j);
        int k=__builtin_ctz((unsigned)ij),l=6-i-j-k;
        if(u[k]==1&&u[l]==1&&p[i][k]==8&&p[i][l]==8&&p[j][k]==8&&p[j][l]==8
            &&p[k][l]==u[i]+u[j]&&eliminated.count(10*min(u[i],u[j])+max(u[i],u[j])))return false;
    }
    return true;
}
// Complete one small triangle directly by possible fourth-edge traces.
// u[i] is the size of the triple not containing i. All joint overlaps
// shared by three labels are disjoint because the fourfold is empty.
bool complete(int a,int b,int c,int t) {
    int p[4][4]={}; p[0][1]=p[1][0]=a;p[0][2]=p[2][0]=b;p[1][2]=p[2][1]=c;
    for(int i=1;i<=7;i++)for(int j=1;j<=7;j++)for(int k=1;k<=7;k++) {
        if(k+t>a||j+t>b||i+t>c) continue;
        int u[4]={i,j,k,t};
        for(int r=max(8,j+k);r<=top;r++)for(int s=max(8,i+k);s<=top;s++) {
            if(!tri(a,r,s,k))continue;
            for(int v=max(8,i+j);v<=top;v++) {
                if(!tri(b,r,v,j)||!tri(c,s,v,i))continue;
                p[3][0]=p[0][3]=r;p[3][1]=p[1][3]=s;p[3][2]=p[2][3]=v;
                if(emptyQ(p,u))return true;
            }
        }
    }
    return false;
}
bool face(int a,int b,int c,int t) {
    if(!tri(a,b,c,t))return false;
    if(t>7)return true;
    T key{a,b,c,t};sort(key.begin(),key.begin()+3);
    auto it=facecache.find(key);
    if(it==facecache.end())it=facecache.emplace(key,complete(key[0],key[1],key[2],t)).first;
    return it->second;
}
// Check each necessary property involving the newly incorporated witness.
bool valid(const V& z,int n) {
    for(int i=1;i<n;i*=2)for(int j=1;j<i;j*=2){
        if(!face(z[i|j],z[i|n],z[j|n],z[i|j|n]))return false;
        for(int k=1;k<j;k*=2)if(z[i|j|k|n]==0){
            int bit[4]={i,j,k,n},u[4],p[4][4]={};
            for(int a=0;a<4;a++) {
                u[a]=z[(i|j|k|n)^bit[a]];
                for(int b=0;b<a;b++)p[a][b]=p[b][a]=z[bit[a]|bit[b]];
            }
            if(!emptyQ(p,u))return false;
        }
    }
    if(!saturation)return true;
    for(int x=1;x<=n;x*=2)for(int y=1;y<x;y*=2)if(z[x|y]==8) {
        auto gap=[&](int w){return z[x|w]-z[x|y|w]+z[y|w]-z[x|y|w];};
        for(int r=1;r<=n;r*=2) if(r!=x&&r!=y&&gap(r)==7) {
            for(int g=1;g<=n;g*=2)if(!(g&(x|y|r))){
                bool empty=gap(r|g)==0,star=z[x|y|g]==1;
                if((empty||star)&&z[r|g]!=8)return false;
                for(int e=1;e<=n;e*=2)if(!(e&(x|y|r|g))&&z[x|y|e]==1){
                    if(empty&&(z[e|g]!=8||z[e|g|r]!=1))return false;
                    if(star&&z[e|g|x|y]==0){
                        int u=z[e|g|r],v=z[e|g]-u;
                        if(min(u,v)<4||max(u,v)>5)return false;
                    }
                }
            }
        }
    }
    return true;
}
bool allowed(const V& cells,const V& w) {
    return valid(totals(add(cells,w)),cells.size());
}
// Enumerate the first trace as actual counts in available cells, not by
// inversion. First assign the four triple cells and the six pair cells;
// pair totals with each old edge determine the four singleton cells.
void initial(const V& cells,const V& avail,V& w,int depth,int left,L& out){
    static const int order[]={7,11,13,14,3,5,6,9,10,12};
    if(depth<10){
        int h=order[depth];
        for(int x=0;x<=min(avail[h],left);x++){
            w[h]=x;
            if(depth>=4) {
                int v=x;
                for(int k=0;k<4;k++)if((order[k]&h)==h)v+=w[order[k]];
                if(!v) continue;
            }
            initial(cells,avail,w,depth+1,left-x,out);
        }
        return;
    }
    const V base=totals(cells);
    for(int b:{1,2,4,8}) w[b]=0;
    V hits=totals(w);
    auto assign=[&](auto&& self,int b,int rest)->void{
        if(b==16) {
            w[0]=rest;
            if(allowed(cells,w))out.push_back(w);
            return;
        }
        int orig=hits[b];
        for(int x=0;x<=min(avail[b],rest);x++){
            int p=orig+x;
            if(p<8||(p>top&&p!=36))continue;
            bool ok=true;
            for(int j=1;j<b;j*=2)if(!face(base[b|j],p,hits[j],hits[j|b])){ok=false;break;}
            if(ok){w[b]=x;hits[b]=p;self(self,b*2,rest-x);}
        }
        hits[b]=orig;
    };
    assign(assign,1,left);
}
// Recompute all possible responses for this particular concrete ban.
// At each label, choose independently how many of the remaining
// demands in each parent cell go to the inside of that label.
L choices(const L& history,const V& ban){
    L list;
    for(const V& cells:history){
        int n=cells.size(),b=n/2; V room=cells;
        for(int m=1;m<(int)ban.size();m++)room[m&(n-1)]-=ban[m];
        room[0]=36;
        for(int v:room)demand(v>=0,"invalid projected ban");
        if(n==16){
            auto it=rootcache.find(room);
            if(it==rootcache.end()) {
                V w(16); L initialList;
                initial(cells,room,w,0,36,initialList);
                it=rootcache.emplace(room,move(initialList)).first;
            }
            list=it->second;
            continue;
        }
        L refined;
        for(const V& old:list) {
            V w(n); V nz;
            for(int m=0;m<b;m++)if(old[m])nz.push_back(m);
            auto rec=[&](auto&& self,int j,int count)->void{
                if(j==(int)nz.size()) {
                    if(count>=8&&(count<=top||count==36)&&allowed(cells,w))refined.push_back(w);
                    return;
                }
                int m=nz[j];
                for(int x=0;x<=old[m];x++) {
                    if(x>room[b+m]||old[m]-x>room[m])continue;
                    w[b+m]=x;w[m]=old[m]-x;
                    self(self,j+1,count+x);
                }
            };
            rec(rec,0,0);
        }
        list.swap(refined);
        if(list.empty())break;
    }
    return list;
}
V unpack(const string& line,int n,char kind) {
    istringstream s(line);char c;demand((s>>c)&&c==kind,"bad record tag");
    V v(n);
    s>>ws;
    while(!s.eof()){
        int i,x;demand((s>>i>>c>>x)&&c==':'&&i>=0&&i<n&&x>0&&x<=36&&v[i]==0,"bad cell record");
        v[i]=x;s>>ws;
    }
    return v;
}
string nextline(istream& in){string s;line_no++;demand(bool(getline(in,s)),"unexpected end of tree");return s;}
void verify(istream& in,L& hist) {
    visits++;const int n=hist.back().size();
    V ban=unpack(nextline(in),n,'b');
    demand(sum(ban)==7&&ban[0]==0,"ban must be 7 in-union points");
    for(int m=1;m<n;m++)demand(ban[m]<=hist.back()[m],"invalid ban capacity");
    L full=choices(hist,ban);
    set<V> pending(full.begin(),full.end());
    demand(pending.size()==full.size(),"duplicate generated response");
    while(true){
        string s=nextline(in);if(s==".")break;
        V w=unpack(s,n,'c');
        demand(pending.erase(w)==1,"unlisted or duplicate response");
        demand(n<256,"excessive proof-tree depth");
        V next=add(hist.back(),w);
        hist.push_back(move(next));verify(in,hist);hist.pop_back();
    }
    demand(pending.empty(),"missing "+to_string(pending.size())+" responses");
}
void check(int cap,int a,int b) {
    top=cap;spread=cap==10?8:7;saturation=cap==11||(cap==14&&a<=5&&b==5);
    if(cap==10)eliminated.clear();
    string path="cap"+to_string(cap)+"-"+to_string(a)+to_string(b)+".tree";
    line_no=0;visits=0;rootcache.clear();facecache.clear();
    ifstream in(path);demand(bool(in),"cannot open "+path);
    cout<<path<<": "<<flush;
    V x(16);x[3]=6;x[7]=x[11]=1;x[13]=a;x[14]=b;
    x[5]=x[9]=7-a;x[6]=x[10]=7-b;
    for(int i:{1,2,4,8})x[i]=36-totals(x)[i];
    demand(sum(x)==106,"invalid tight quartet");
    L hist{x}; verify(in,hist); string extra;demand(!getline(in,extra),"trailing data");
    cout<<visits<<" complete ban nodes, "<<rootcache.size()<<" base demands"<<endl;
    eliminated.insert(10*a+b);
}
int main(){
    try{
        check(14,6,7); check(14,6,6); check(14,5,6);
        eliminated.insert(77); // analytic or Lean Closure77
        check(14,4,5); check(14,5,5);
        eliminated.clear(); eliminated.insert(56); // alternate cap 11 route
        check(11,4,5); check(11,5,5);
        check(10,5,5);
        return 0;
    }catch(exception& e){cerr<<"FAILED: "<<e.what()<<endl;return 1;}
}
