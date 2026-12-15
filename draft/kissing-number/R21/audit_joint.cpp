#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
int n,K,ng,best; unsigned long long nodes,leaves;
vector<int> binv,cap,chosen,hist; vector<vector<int>> group,conf;
void visit(int i,int score){
 ++nodes;
 if(i==ng){++leaves;best=max(best,score);return;}
 visit(i+1,score);
 for(int j:group[i]){
  bool ok=true;
  for(int k:chosen)if(conf[j][k]){ok=false;break;}
  if(!ok)continue;
  for(int l=binv[j]-1;l<K;l++)if(hist[l]>=cap[l]){ok=false;break;}
  if(!ok)continue;
  for(int l=binv[j]-1;l<K;l++)++hist[l];chosen.push_back(j);
  visit(i+1,score+K-binv[j]+1);
  chosen.pop_back();for(int l=binv[j]-1;l<K;l++)--hist[l];
 }
}
int main(){int expected;cin>>n>>K>>ng>>expected;assert(n>=0&&K>0&&ng>=0);binv.resize(n);cap.resize(K);hist.assign(K,0);group.resize(ng);conf.assign(n,vector<int>(n));for(int &x:binv)cin>>x;for(int &x:cap)cin>>x;vector<int> seen(n);for(auto &g:group){int a;cin>>a;g.resize(a);for(int &x:g){cin>>x;assert(x>=0&&x<n);seen[x]++;}}for(int x:seen)assert(x==1);for(int i=0;i<n;i++)for(int j=0;j<n;j++)cin>>conf[i][j];for(int i=0;i<n;i++)for(int j=0;j<n;j++)assert(conf[i][j]==conf[j][i]);visit(0,0);assert(best==expected);cout<<"PASS exhaustive reward "<<best<<" nodes "<<nodes<<" leaves "<<leaves<<"\n";}
