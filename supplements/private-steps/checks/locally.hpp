#pragma once
// Local tests for "Two private steps and covers in ranks at least three".
// Based in part on Javi Lopez, positive-radius, checks/rows.hpp and
// checks/local_force.hpp. The privacy test here uses two single steps.
// Copyright (c) 2026 Javi Lopez. MIT, see ../LICENSE.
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
inline int k = 4;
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
// Check the complete lists at the original representatives.
bool valid(const Rows& M, const Lists& L) {
    require(M.size() == L.size(), "private list count");
    for (Mask u : M) require(size(u) == k, "wrong rank");
    if (!packing(M)) return false;
    for (size_t i = 0; i < M.size(); ++i) {
        require(!L[i].empty(), "empty list");
        for (Mask p : L[i]) {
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
                if (depth < 2) {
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
// In the test below, positions in a bit mask index rows of F.
// The first h rows of F must be the original representatives.
bool local(const Rows& F, size_t h) {
    ++tests;
    if ((h != 2 && h != 3) || F.size() >= 32 || F.size() < h)
        throw std::logic_error("local test dimensions");
    std::array<Mask,32> allowed{};
    for (size_t i=0; i<F.size(); ++i) {
        if (size(F[i]) != k) throw std::logic_error("rank in local test");
        for (size_t j=0; j<i; ++j) {
            if (F[i]==F[j]) throw std::logic_error("repeated row");
            if (!touch(F[i],F[j])) {
                allowed[i] |= bit(j);
                allowed[j] |= bit(i);
            }
        }
    }
    Mask original = bit(h)-1, early = original;
    for (size_t i=h; i<F.size(); ++i)
        if (size(allowed[i] & original) == int(h)-1) early |= bit(i);
    auto admissible = [&](Mask partial,Mask extensions) {
        if (size(extensions) == 1) {
            Mask N = partial | extensions;
            return size(N & original) < int(h)-2 || size(N & early) < int(h)-1;
        }
        // Two mutually avoiding extensions would augment the packing.
        for (Mask a=extensions; a; a &= a-1)
            if (allowed[std::countr_zero(a)] & extensions) return false;
        return true;
    };
    for (size_t i=0; i<F.size(); ++i) {
        if (h==2) {
            if (!admissible(bit(i),allowed[i])) return false;
        } else {
            for (size_t j=0; j<i; ++j)
                if ((allowed[i] & bit(j)) &&
                    !admissible(bit(i)|bit(j),allowed[i]&allowed[j])) return false;
        }
    }
    return true;
}
bool checked(const Rows& F,size_t h) {
    bool first = local(F,h);
    if (direct(F,h) != first) throw std::logic_error("independent local tests disagree");
    return first;
}
// Connectedness of the contact graph induced by the positions in I.
// L contains the complete private lists at the original packing.
bool connected(Mask I,const Lists& L) {
    require(I!=0,"empty index set");
    Mask reached=I&-I;
    for (;;) {
        Mask before=reached;
        for (size_t u=0; u<L.size(); ++u) if (reached & bit(u))
            for (size_t v=0; v<L.size(); ++v) if (I & bit(v))
                for (Mask p:L[u]) if (!avoids(p,L[v])) reached|=bit(v);
        if (before==reached) return reached==I;
    }
}
// F starts with rows prescribed in the induced family on all positions.
// Iterate the pairs and triples that contain at least one original single.
// The intersection of all valid local completions is again mandatory.
bool refine(const Rows& M,const Lists& L,Rows& F) {
    if (!valid(M,L)) return false;
    require(M.size()>=3 && connected(bit(M.size())-1,L),"disconnected pool");
    for (size_t i=0; i<M.size(); ++i) {
        add(F,M[i]);
        for (Mask p : L[i]) add(F,p);
    }
    for (Mask I=0; I<bit(M.size()); ++I) if (size(I)==2 || size(I)==3) {
        bool single = false;
        Rows B,other;
        for (size_t i=0; i<M.size(); ++i) {
            if (I & bit(i)) {
                B.push_back(M[i]);
                if (L[i].size()==1) single = true;
            } else other.push_back(M[i]);
        }
        if (!single || !connected(I,L)) continue;
        if (size(I)==2) {
            bool triple=false;
            for (size_t j=0; j<M.size(); ++j)
                if (!(I&bit(j)) && connected(I|bit(j),L)) triple=true;
            require(triple,"no connected triple containing the tested pair");
        }
        Rows pool=B,E;
        for (Mask r : F) if (avoids(r,other)) add(pool,r);
        for (Mask r : shared(B))
            if (avoids(r,other) && !contains(pool,r)) E.push_back(r);
        Mask common=bit(E.size())-1;
        bool possible=false;
        for (Mask s=0; s<bit(E.size()); ++s) {
            Rows G=pool;
            for (size_t i=0; i<E.size(); ++i) if (s & bit(i)) G.push_back(E[i]);
            if (!checked(G,B.size())) continue;
            possible=true;
            common &= s;
            if (!common) break;
        }
        if (!possible) return false;
        for (size_t i=0; i<E.size(); ++i) if (common & bit(i)) add(F,E[i]);
    }
    return true;
}
