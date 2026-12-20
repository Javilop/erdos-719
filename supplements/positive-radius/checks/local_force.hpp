#pragma once
#include "rows.hpp"
#include <iterator>
namespace local {
bool forced(const Rows& M,const Lists& P,Rows& F){
    if(!packing(M))return false;
    for(size_t i=0;i<M.size();++i){
        insert(F,M[i]);
        for(Row p:P[i]){
            if(!is_private(p,i,M))return false;
            insert(F,p);
        }
    }
    for(Row mask=0;mask<bit(M.size());++mask)if(size(mask)==3||size(mask)==2){
        bool singles=false;
        for(size_t i=0;i<M.size();++i)if((mask&bit(i))&&P[i].size()==1)singles=true;
        if(!singles)continue;
        Rows B,other;
        for(size_t i=0;i<M.size();++i){
            if(mask&bit(i))B.push_back(M[i]);else other.push_back(M[i]);
        }
        Rows pool=B,E;
        for(Row x:F)if(compatible(x,other))insert(pool,x);
        for(Row x:shared(B))if(compatible(x,other)&&!std::count(pool.begin(),pool.end(),x))E.push_back(x);
        Row always=bit(E.size())-1;bool valid=false;
        for(Row s=0;s<bit(E.size());++s){
            Rows G=pool;
            for(size_t i=0;i<E.size();++i)if(s&bit(i))G.push_back(E[i]);
            if(!residuals(G,int(B.size()),false))continue;
            valid=true;always&=s;
            if(!always)break;
        }
        if(!valid)return false;
        for(size_t i=0;i<E.size();++i)if(always&bit(i))insert(F,E[i]);
    }
    return true;
}
bool augment2(const Rows& pool,int need,Rows& chosen,size_t start=0) {
    if(!need)return true;
    for(size_t i=start;i+size_t(need)<=pool.size();++i)if(compatible(pool[i],chosen)){
        chosen.push_back(pool[i]);
        if(augment2(pool,need-1,chosen,i+1))return true;
        chosen.pop_back();
    }
    return false;
}
}
