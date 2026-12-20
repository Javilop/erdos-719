#pragma once
// Local tests for "One private step and face covers, Part B".
// Based in part on Javi Lopez, positive-radius, checks/rows.hpp and
// checks/local_force.hpp. The privacy test here uses one step.
// Copyright (c) 2026 Javi Lopez. MIT, see ../../LICENSE.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Mask = std::uint32_t;
using Rows = std::vector<Mask>;
using Lists = std::vector<Rows>;
using std::size_t;
constexpr int k = 4;
inline std::uint64_t tests = 0;

void require(bool ok, const std::string& msg) {
    if (!ok) throw std::logic_error(msg);
}
Mask bit(size_t i) {
    if (i >= 32) throw std::out_of_range("bit position");
    return Mask{1} << i;
}
int size(Mask r) { return std::popcount(r); }
Rows bits(Mask x) {
    Rows v;
    for (; x; x &= x-1) v.push_back(x & -x);
    return v;
}
const std::string alphabet = "0123456789ABCDEFGHIJKLMNOPQRSTUV";
Mask word(const std::string& s) {
    Mask r = 0;
    for (char c : s) {
        size_t i = alphabet.find(c);
        require(i < 32 && !(r & bit(i)), "invalid point");
        r |= bit(i);
    }
    return r;
}
Rows rows(const std::string& s) {
    Rows a;
    require(s.empty() || (s.size()+1) % 5 == 0, "row syntax");
    for (size_t i = 0; i < s.size(); i += 5) {
        Mask r = word(s.substr(i,4));
        require(size(r) == 4, "invalid four-set");
        a.push_back(r);
    }
    return a;
}
Mask united(const Rows& v) {
    Mask r = 0;
    for (Mask x : v) r |= x;
    return r;
}
bool contains(const Rows& v, Mask r) {
    return std::find(v.begin(),v.end(),r) != v.end();
}
void add(Rows& v, Mask r) { if (!contains(v,r)) v.push_back(r); }
bool touch(Mask x, Mask y) { return size(x & y) >= k-1; }
bool avoids(Mask x, const Rows& v) {
    for (Mask y : v) if (touch(x,y)) return false;
    return true;
}
bool packing(const Rows& v) {
    for (size_t i = 0; i < v.size(); ++i)
        for (size_t j = 0; j < i; ++j)
            if (touch(v[i],v[j])) return false;
    return true;
}
bool is_private(Mask x, size_t i, const Rows& M) {
    if (x == M[i] || !touch(x,M[i])) return false;
    for (size_t j = 0; j < M.size(); ++j)
        if (j != i && touch(x,M[j])) return false;
    return true;
}
// Check the observed private rows at the original representatives.
bool valid(const Rows& M, const Lists& L) {
    require(M.size() == L.size(), "private list count");
    for (Mask u : M) require(size(u) == k, "wrong rank");
    if (!packing(M)) return false;
    for (size_t i = 0; i < M.size(); ++i) {
        require(!L[i].empty(), "empty list");
        for (Mask p : L[i]) {
            for (Mask q : L[i]) if (!touch(p,q)) return false;
            require(size(p) == k, "private row has wrong rank");
            if (!is_private(p,i,M)) return false;
        }
    }
    return true;
}
// Every further row contains a face of each of two representatives.
Rows shared(const Rows& M) {
    Rows v;
    for (size_t i = 0; i < M.size(); ++i)
        for (size_t j = 0; j < i; ++j) {
            Mask z = M[i] & M[j];
            if (size(z) != k-2) continue;
            for (Mask a : bits(M[i] ^ z))
                for (Mask b : bits(M[j] ^ z)) add(v,z|a|b);
        }
    return v;
}
// Try every increasing subsequence, keeping only packings.
bool has_packing(const Rows& F, size_t need, Rows& chosen, size_t start=0) {
    if (!need) return true;
    for (size_t i=start; i+need<=F.size(); ++i) if (avoids(F[i],chosen)) {
        chosen.push_back(F[i]);
        bool yes = has_packing(F,need-1,chosen,i+1);
        chosen.pop_back();
        if (yes) return true;
    }
    return false;
}
bool has_packing(const Rows& F, size_t need) {
    Rows empty;
    return has_packing(F,need,empty);
}
// Direct verification used as a control. Generate actual single steps.
// An available replacement avoids all other representatives. The explicit
// contact with the replaced row follows from the packing bound.
bool direct(const Rows& F, size_t h) {
    if (has_packing(F,h+1)) return false;
    Rows M(F.begin(),F.begin()+h);
    auto visit = [&](auto&& self,int depth)->bool {
        for (size_t i=0; i<h; ++i) {
            bool positive = false;
            for (Mask r : F) if (is_private(r,i,M)) {
                positive = true;
                if (depth < 1) {
                    Mask saved = M[i];
                    M[i] = r;
                    bool good = self(self,depth+1);
                    M[i] = saved;
                    if (!good) return false;
                } else break;
            }
            if (!positive) return false;
        }
        return true;
    };
    return visit(visit,0);
}

// A position mask indexes the given representatives.
Mask owners(Mask x, const Rows& M) {
    Mask result=0;
    for (size_t i=0; i<M.size(); ++i)
        if (touch(x,M[i])) result|=bit(i);
    return result;
}
struct Record {
    Rows M;
    Lists L;
    Rows given;
    Mask singles() const {
        Mask result=0;
        for (size_t i=0;i<L.size();++i)
            if (L[i].size()==1) result|=bit(i);
        return result;
    }
    Mask support() const {
        Mask points=united(M)|united(given);
        for (const Rows& v:L) points|=united(v);
        return points;
    }
    bool proper() const {
        if (!valid(M,L)) return false;
        for (Mask x:given)
            if (size(x)!=4 || size(owners(x,M))<2) return false;
        return true;
    }
    Rows pool() const {
        Rows v=M;
        for (const Rows& ps:L) for (Mask p:ps) add(v,p);
        for (Mask x:given) add(v,x);
        return v;
    }
};
// Forward compatibility graph on rows, used in the gain test.
using Large=std::uint64_t;
bool extend_packing(const Large* next, Large available, int need) {
    if (!need) return true;
    while (std::popcount(available)>=need) {
        int i=std::countr_zero(available);
        available &= available-1;
        if (extend_packing(next,available & next[i],need-1)) return true;
    }
    return false;
}
bool improves(const Rows& F,int m) {
    if (F.size()>=64) return has_packing(F,m+1);
    Large next[64]{};
    for (size_t i=0;i<F.size();++i)
        for (size_t j=0;j<i;++j)
            if (!touch(F[i],F[j])) next[j] |= Large{1}<<i;
    return extend_packing(next,(Large{1}<<F.size())-1,m+1);
}
// All contacts between observed private rows are actual contacts.
// Require a gain only at the indicated targets and only when the
// pair belongs to a known connected triple with an original single.
bool gains(const Record& A,Mask targets) {
    size_t n=A.M.size();
    require(n<=7,"too many positions");
    Mask single=A.singles();
    Mask adjacent[7]{};
    for (size_t i=0;i<n;++i) for (size_t j=0;j<i;++j)
        for (Mask p:A.L[i]) if (!avoids(p,A.L[j])) {
            adjacent[i]|=bit(j); adjacent[j]|=bit(i);
            break;
        }
    Lists clauses;
    Rows F=A.pool();
    for (size_t i=0;i<n;++i) for (size_t j=0;j<n;++j) {
        if (!(targets&bit(j)) || !(adjacent[i]&bit(j))) continue;
        Mask near=adjacent[i]|adjacent[j];
        if (size(near)<3 || !(near&single)) continue;
        for (Mask p:A.L[i]) {
            if (std::any_of(A.L[j].begin(),A.L[j].end(),
                            [p](Mask q){return !touch(p,q);})) continue;
            Rows possible;
            for (Mask y:shared({A.M[i],A.M[j]}))
                if (owners(y,A.M)==(bit(i)|bit(j)) && !touch(p,y))
                    add(possible,y);
            if (possible.empty()) return false;
            if (possible.size()==1) add(F,possible.front());
            else clauses.push_back(possible);
        }
    }
    auto visit=[&](auto&& self,size_t index)->bool {
        if (improves(F,int(n))) return false;
        for (;index<clauses.size();++index) {
            const Rows& C=clauses[index];
            if (std::any_of(C.begin(),C.end(),[&](Mask y){return contains(F,y);}))
                continue;
            for (Mask y:C) {
                F.push_back(y);
                if (self(self,index+1)) return true;
                F.pop_back();
            }
            return false;
        }
        return true;
    };
    return visit(visit,0);
}
// Cross-check the enumerated two- and three-position families by
// generating a step explicitly and by testing the resulting losses.
bool checked(const Rows& F,size_t h) {
    ++tests;
    Record A;
    A.M=Rows(F.begin(),F.begin()+h); A.L.resize(h);
    for (size_t i=h;i<F.size();++i) {
        Mask S=owners(F[i],A.M);
        require(S!=0,"unowned row");
        if (size(S)==1) A.L[std::countr_zero(S)].push_back(F[i]);
        else A.given.push_back(F[i]);
    }
    require(A.proper(),"pattern data");
    bool value=!improves(F,int(h));
    for (size_t i=0;i<h && value;++i)
        for (Mask p:A.L[i])
            for (size_t j=0;j<h;++j) if (j!=i) {
                bool found=false;
                for (Mask x:A.L[j]) if (!touch(p,x)) found=true;
                for (Mask x:A.given)
                    if (owners(x,A.M)==(bit(i)|bit(j)) && !touch(p,x)) found=true;
                if (!found) value=false;
            }
    require(value==direct(F,h),"independent tests disagree");
    return value;
}
