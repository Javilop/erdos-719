// Shared incidence representation of finite four-set packings.
// The files enumerate.cpp and prune.cpp are separate executables.
#pragma once
#ifdef NDEBUG
#error "Build without NDEBUG"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Rows=vector<int>;
using Key=vector<int>;
int bits(int u){return __builtin_popcount((unsigned)u);}
int points(const Rows&W){int u=0;for(int f:W)u|=f;return u;}
template<class Fn> void each(int u,Fn fn){
    while(u){int x=u&-u;u-=x;fn(x);}
}
vector<int> profile(const Rows&W){
    // Isomorphism invariant on each row.
    int d[32]={0};
    for(int f:W)each(f,[&](int x){++d[__builtin_ctz((unsigned)x)];});
    vector<int> p;
    for(int f:W){
        int z=0;
        each(f,[&](int x){z+=1<<(4*d[__builtin_ctz((unsigned)x)]);});
        for(int g:W)z+=(bits(f&g)==2);
        p.push_back(z);
    }
    return p;
}
Key signature(const Rows&W){
    auto p=profile(W);
    sort(p.begin(),p.end());
    return p;
}
Key canonical(const Rows&W){
    // Order row classes by the invariant. Try all permutations inside each.
    map<int,vector<int>> by;
    auto p=profile(W);
    for(int i=0;i<(int)W.size();++i)by[p[i]].push_back(i);
    vector<vector<int>> blocks;
    for(auto &i:by)blocks.push_back(i.second);
    int U=points(W),col[32]={0};
    Key best;
    function<void(int,int)> visit=[&](int j,int pos){
        if(j==(int)blocks.size()){
            Key s;
            each(U,[&](int a){s.push_back(col[__builtin_ctz((unsigned)a)]);});
            sort(s.begin(),s.end());
            if(best.empty()||s<best)best=s;
            return;
        }
        auto &v=blocks[j];
        do {
            int p=pos;
            for(int i:v){
                each(W[i],[&](int a){col[__builtin_ctz((unsigned)a)]|=1<<p;});
                ++p;
            }
            visit(j+1,p);
            p=pos;
            for(int i:v){
                each(W[i],[&](int a){col[__builtin_ctz((unsigned)a)]^=1<<p;});
                ++p;
            }
        }while(next_permutation(v.begin(),v.end()));
    };
    visit(0,0);
    return best;
}
Rows restore(const Key&k,int m){
    Rows W(m);
    for(int j=0;j<(int)k.size();++j)
        for(int i=0;i<m;++i)if(k[j]>>i&1)W[i]|=1<<j;
    return W;
}
