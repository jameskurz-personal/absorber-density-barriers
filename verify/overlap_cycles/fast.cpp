// Exact density check via residual transshipment. Input uses zero-based point labels, roots first.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>
using namespace std;
using I=long long;
struct Net{
 vector<vector<int>> adj; vector<int> end; vector<I> cap;
 vector<int> par,seen,q; int stamp=0;
 vector<pair<int,I>> undo;
 Net(int n):adj(n),par(n),seen(n),q(n){}
 void add(int u,int v,I c){
   adj[u].push_back(end.size()); end.push_back(v); cap.push_back(c);
   adj[v].push_back(end.size()); end.push_back(u); cap.push_back(0);
 }

 vector<int> level,ptr;
 I dfs(int v,int t,I limit){
    if(v==t)return limit;
    I sent=0;
    for(int &j=ptr[v];j<(int)adj[v].size();++j){
       int a=adj[v][j],w=end[a]; if(!cap[a] || level[w]!=level[v]+1)continue;
       I d=dfs(w,t,min(limit-sent,cap[a]));sent+=d;cap[a]-=d;cap[a^1]+=d;
       if(sent==limit)break;
    }
    return sent;
 }
 I dinic(int s,int t){
   I ans=0;
   for(;;){
      level.assign(adj.size(),-1);level[s]=0;q[0]=s;int h=0,k=1;
      while(h<k){int u=q[h++];
        for(int a:adj[u])if(cap[a] && level[end[a]]<0){
           level[end[a]]=level[u]+1;q[k++]=end[a];
        }
      }
      if(level[t]<0)return ans;
      ptr.assign(adj.size(),0);ans+=dfs(s,t,1LL<<55);
   }
 }
 I push(int s,int t,I want,bool save){
   I sent=0;
   while(sent<want){
     ++stamp; seen[s]=stamp; q[0]=s; int h=0,k=1;
     while(h<k && seen[t]!=stamp){
       int u=q[h++];
       for(int a:adj[u]) if(cap[a] && seen[end[a]]!=stamp){
          int v=end[a]; seen[v]=stamp; par[v]=a; q[k++]=v; if(v==t)break;
       }
     }
     if(seen[t]!=stamp)break;
     I d=want-sent;
     for(int v=t;v!=s;v=end[par[v]^1])d=min(d,cap[par[v]]);
     for(int v=t;v!=s;v=end[par[v]^1]){
       int a=par[v]; cap[a]-=d;cap[a^1]+=d;if(save)undo.emplace_back(a,d);
     }
     sent+=d;
   }
   return sent;
 }
 void reset(){for(auto [a,d]:undo){cap[a]+=d;cap[a^1]-=d;}undo.clear();}
};
int main(){
 int m,n,r,roots;
 while(cin>>m>>n>>r>>roots){
   vector<vector<int>> E(m,vector<int>(r));
   for(auto& e:E)for(int& v:e)cin>>v;
   I a=m,b=n-roots;int tries=0;
   for(;;){
     I g=gcd(a,b);a/=g;b/=g; ++tries;
     int t=m+n;
     Net f(t+2);
     for(int i=0;i<m;++i)for(int v:E[i])f.add(i,m+v,1LL<<52);
     for(int v=roots;v<n;++v)f.add(m+v,t,a);
     int bad=-1;
     for(int i=0;i<m;++i)f.add(t+1,i,b);
     if(f.dinic(t+1,t)<m*b)bad=0;
     if(bad>=0){
       I x=0,y=0;
       for(int i=0;i<m;++i)x+=f.level[i]>=0;
       for(int i=roots;i<n;++i)y+=f.level[m+i]>=0;
       assert(y && x*b>y*a);a=x;b=y;continue;
     }
     if(roots){cout<<a<<"/"<<b<<" ";roots=0;continue;}
     I extra=r*a-b;
     for(int i=0;i<m && extra>0;++i){
       if(f.push(i,i?i-1:t,extra,false)<extra){bad=i;break;}

     }
     if(bad<0){cout<<a<<"/"<<b<<" "<<tries<<endl;break;}
     I x=-1,y=-r;
     for(int i=0;i<m;++i)x+=f.seen[i]==f.stamp;
     for(int i=0;i<n;++i)y+=f.seen[m+i]==f.stamp;
     assert(y>0 && x*b>y*a);a=x;b=y;
   }
 }
}
