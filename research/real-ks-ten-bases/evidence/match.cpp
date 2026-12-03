// Exact injective edge-subgraph matcher; report one vertex map for each first hit.
#include <algorithm>
#include <bit>
#include <chrono>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using U=uint32_t;using G=std::vector<U>;
int pop(U &s){int i=std::countr_zero(s);s&=s-1;return i;}
std::vector<G> load(char const*p){std::ifstream f(p);if(!f)throw 1;std::vector<G> gs;std::string line;while(std::getline(f,line)){std::istringstream in(line);int n,m;if(!(in>>n>>m)||n>31)throw 2;G g(n);for(int i=0;i<m;i++){int a,b;char c;if(!(in>>a>>c>>b)||c!='-'||a==b||a<0||b<0||a>=n||b>=n)throw 3;g[a]|=1u<<b;g[b]|=1u<<a;}gs.push_back(g);}return gs;}
bool match(const G&p,const G&g,std::vector<int>&out){int n=p.size(),m=g.size();if(n>m)return false;std::vector<U>d(n);std::vector<int>mp(n,-1);for(int i=0;i<n;i++){for(int j=0;j<m;j++)if(std::popcount(p[i])<=std::popcount(g[j]))d[i]|=1u<<j;if(!d[i])return false;}auto dfs=[&](auto&&rec,int k,U used)->bool{if(k==n){out=mp;return true;}int u=-1;U best=0;for(int j=0;j<n;j++)if(mp[j]<0){U v=d[j]&~used;for(U adj=p[j];adj&&v;){int a=pop(adj);if(mp[a]>=0)v&=g[mp[a]];}if(!v)return false;if(u<0||std::popcount(v)<std::popcount(best)||(std::popcount(v)==std::popcount(best)&&std::popcount(p[j])>std::popcount(p[u]))){u=j;best=v;}}while(best){int j=pop(best);mp[u]=j;if(rec(rec,k+1,used|(1u<<j)))return true;}mp[u]=-1;return false;};return dfs(dfs,0,0);}
int main(int argc,char**argv){if(argc!=4)return 2;auto pats=load(argv[1]),hosts=load(argv[2]);bool all=std::string(argv[3])=="all";auto start=std::chrono::steady_clock::now();for(int i=0;i<(int)hosts.size();i++)for(int j=0;j<(int)pats.size();j++){std::vector<int>mp;if(match(pats[j],hosts[i],mp)){std::cout<<i<<" "<<j;for(auto v:mp)std::cout<<" "<<v;std::cout<<"\n";if(!all)break;}}std::cerr<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";}
