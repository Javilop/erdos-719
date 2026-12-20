#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Row = std::uint32_t;
using Rows = std::vector<Row>;
using Lists = std::vector<Rows>;
using Pattern = std::pair<Rows,Rows>;
using std::size_t;
void check(bool ok, const std::string& msg) {
    if (!ok) throw std::logic_error(msg);
}
Row bit(int i) {return Row(1)<<i;}
int size(Row r) {return std::popcount(r);}
Row only(Row r) {
    check(size(r)==1,"one point required");
    return r;
}
void insert(Rows& v,Row x) {
    if (std::find(v.begin(),v.end(),x)==v.end()) v.push_back(x);
}
Rows points(Row r) {
    Rows v;
    for (;r;r&=r-1) v.push_back(r&-r);
    return v;
}
const std::string alphabet="0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ";
Row row(const std::string& s) {
    Row r=0;
    for (char c:s) {
        size_t i=alphabet.find(c);
        check(i<32 && !(r&bit(i)),"invalid point");
        r|=bit(i);
    }
    return r;
}
Rows rows(const std::string& s) {
    Rows a;
    for (size_t i=0;i<s.size();i+=5) {
        Row x=row(s.substr(i,4));
        check(size(x)==4,"row size");
        a.push_back(x);
    }
    return a;
}
std::string show(Row r) {
    std::string out;
    for (Row x:points(r)) out+=alphabet[std::countr_zero(x)];
    return out;
}
std::string show(const Rows& v) {
    std::string out;
    for (Row r:v) out+=(out.empty()?"":" ")+show(r);
    return out;
}
Row united(const Rows& v) {
    Row r=0;
    for(Row x:v)r|=x;
    return r;
}
bool touch(Row x,Row y) {return size(x&y)>=3;}
bool compatible(Row x,const Rows& v) {
    for(Row y:v)if(touch(x,y))return false;
    return true;
}
bool packing(const Rows& v) {
    for (size_t i=0;i<v.size();++i)
        for(size_t j=0;j<i;++j)
            if(touch(v[i],v[j]))return false;
    return true;
}
bool is_private(Row x,size_t i,const Rows& M) {
    if(x==M[i]||!touch(x,M[i]))return false;
    for(size_t j=0;j<M.size();++j)
        if(i!=j && touch(x,M[j]))return false;
    return true;
}
bool valid(const Rows& M,const Rows& P) {
    if(M.size()!=P.size() || !packing(M))return false;
    for(size_t i=0;i<M.size();++i) if(!is_private(P[i],i,M))return false;
    return true;
}
// All ways to complete prescribed representatives and private lists
// on two or three positions. Additional rows come from two owners.
Rows shared(const Rows& M) {
    Rows v;
    for (size_t i=0;i<M.size();++i)
        for(size_t j=0;j<i;++j) {
            Row z=M[i]&M[j];
            if(size(z)!=2)continue;
            for(Row a:points(M[i]^z))
                for(Row b:points(M[j]^z))insert(v,z|a|b);
        }
    return v;
}
bool residuals(const Rows& F,int m,bool exact) {
    check(m==2 || m==3,"local rank");
    int n=int(F.size());
    check(n<32,"local row limit");
    std::array<Row,32> allowed{};
    for(int i=0;i<n;++i)
        for(int j=0;j<i;++j)
            if(!touch(F[i],F[j])) {
                allowed[i]|=bit(j);allowed[j]|=bit(i);
            }
    auto good=[&](Row r) {
        if(!r)return true;
        if(size(r)==1 || (exact&&size(r)>2))return false;
        for(Row a=r;a;a&=a-1)
            if(allowed[std::countr_zero(a)]&r)return false;
        return true;
    };
    // With m=3, rows 0,1,2 are the representatives. A unique
    // extension is allowed only if none of these three rows
    // occurs in the resulting packing, and exact is false.
    for(int i=0;i<n;++i) {
        if(m==2) {
            if(!good(allowed[i]))return false;
        }else for(int j=0;j<i;++j) {
            if(!(allowed[i]&bit(j)))continue;
            Row r=allowed[i]&allowed[j];
            if(!good(r) && (exact||j<3||size(r)!=1||(r&7)))return false;
        }
    }
    return true;
}
bool possible(const Rows& M,const Lists& P) {
    check(M.size()==P.size() && packing(M),"packing and private lists");
    Rows F=M;
    for(size_t i=0;i<P.size();++i) for(Row r:P[i]) {
        check(is_private(r,i,M),"private");
        F.push_back(r);
    }
    Rows E=shared(M);
    for(Row mask=0;mask<bit(E.size());++mask) {
        Rows G=F;
        for(size_t i=0;i<E.size();++i)if(mask&bit(i))G.push_back(E[i]);
        if(residuals(G,int(M.size()),false))return true;
    }
    return false;
}
