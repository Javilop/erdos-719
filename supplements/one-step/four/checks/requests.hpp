#pragma once
// The obstruction and overlap tests in "One private step and face covers, Part B".
// Copyright (c) 2026 Javi Lopez. MIT, see ../../LICENSE.
#include "locally.hpp"
#include <numeric>
namespace requests {

struct Stats {
    std::uint64_t raw=0, failed=0, forms=0, kept=0;
    std::uint64_t labels=0, extensions=0, other=0;
    std::uint64_t joints=0, proper=0, weak=0, additions=0, fuller=0;
};
Stats stats;
Mask fresh(Mask support) {
    require(support!=~Mask{0},"no free label");
    return ~support & -~support;
}
// A selection can use one option at each rich owner while avoiding
// all single options. Contacts amongst the singles themselves are allowed.
bool selection(const Record& A,Mask T) {
    Mask S=A.singles(), W=owners(T,A.M);
    Rows chosen;
    for (size_t j=0;j<A.M.size();++j)
        if ((S&W)&bit(j)) {
            require(!touch(A.L[j][0],T),"single option expected");
            chosen.push_back(A.L[j][0]);
        }
    auto visit=[&](auto&& self,Mask left)->bool {
        if (!left) return true;
        size_t i=std::countr_zero(left);
        for (Mask q:A.L[i]) if (!touch(q,T) && avoids(q,chosen)) {
            chosen.push_back(q);
            if (self(self,left&(left-1))) return true;
            chosen.pop_back();
        }
        return false;
    };
    return visit(visit,W & ~S);
}
// In the initial records only, the first s positions are single,
// and all remaining lists have length two.
Rows canonical(const Record& A, size_t s) {
    size_t m=A.M.size();
    Rows permutation(m),best;
    std::iota(permutation.begin(),permutation.end(),0);
    do {
        if (std::any_of(permutation.begin(),permutation.begin()+s,
                        [s](Mask x){return x>=s;})) continue;
        for (Mask flip=0;flip<bit(m-s);++flip) {
            Rows ordered=A.given;
            for (size_t i=0;i<m;++i) {
                size_t id=permutation[i];
                ordered.push_back(A.M[id]);
                if (i<s) ordered.push_back(A.L[id][0]);
                else {
                    size_t rev=(flip>>(i-s))&1;
                    ordered.push_back(A.L[id][rev]);
                    ordered.push_back(A.L[id][1-rev]);
                }
            }
            Rows key;
            for (Mask p:bits(A.support())) {
                Mask code=0;
                for (size_t i=0;i<ordered.size();++i)
                    if (p&ordered[i]) code|=bit(i);
                key.push_back(code);
            }
            std::sort(key.begin(),key.end());
            if (best.empty() || key<best) best=key;
        }
    } while (std::next_permutation(permutation.begin(),permutation.end()));
    return best;
}
// Starting at the marked single (index zero), generate every possible
// further single neighbor in L. The two substitutions need at most two
// points outside the current support.
bool safe_at_zero(const Record& A) {
    ++stats.labels;
    Mask U=A.M[0], P=A.L[0][0], T=A.given[0];
    Mask marked=U&~T;
    require(size(marked)==1 && (P&marked),"marked direction");
    Mask universe=A.support();
    universe|=fresh(universe); universe|=fresh(universe);
    for (Mask a:bits(P)) for (Mask b:bits(universe^P)) {
        Mask Q=P^a^b;
        for (Mask x:bits(Q)) for (Mask y:bits(universe^Q)) {
            Mask V=Q^x^y;
            if (size(U&V)!=2 || touch(V,T)) continue;
            ++stats.extensions;
            Record B=A;
            B.M.push_back(V); B.L.push_back({Q});
            if (!B.proper()) continue;
            // Unique shared row avoiding P and Q, whether present or not.
            Mask common=0;
            for (Mask R:shared({U,V})) if (!touch(R,P) && !touch(R,Q)) {
                require(!common,"two different requests");
                common=R;
            }
            require(common!=0,"no request");
            if ((U&~common)==marked) continue;
            ++stats.other;
            if (gains(B,B.singles())) return false;
        }
    }
    return true;
}
void designate(const Record& A,size_t s,std::vector<Record>& marked) {
    for (size_t i=0;i<s;++i) {
        bool contact=false;
        for (size_t j=s;j<A.M.size();++j)
            if (!avoids(A.L[i][0],A.L[j])) contact=true;
        if (!contact) continue;
        Record B=A;
        std::swap(B.M[0],B.M[i]); std::swap(B.L[0],B.L[i]);
        if (safe_at_zero(B)) {
            marked.push_back(B);
            return;
        }
    }
    throw std::logic_error("failed to designate a single");
}
// Each observed option has data (h,j). In a two-option list sort the
// pairs lexicographically. If h is equal, name fresh tips in this order.
void generate(int m,int s,std::vector<Record>& marked) {
    Stats before=stats;
    Record A;
    Mask T=bit(4)-1;
    A.given={T};
    for (int i=0;i<m;++i) A.M.push_back(T^bit(i)^bit(4+i));
    std::set<Rows> seen;
    auto visit=[&](auto&& self,int i,int next)->void {
        if (i==m) {
            ++stats.raw;
            if (selection(A,T)) return;
            ++stats.failed;
            if (!seen.insert(canonical(A,s)).second) return;
            ++stats.forms;
            require(A.proper(),"improper initial record");
            if (!gains(A,A.singles())) return;
            ++stats.kept;
            designate(A,s,marked);
            return;
        }
        auto allowed=[&](int h,int j){
            return h!=i && j!=4+i && (h>=m || j!=4+h);
        };
        for (int h=0;h<4;++h) for (int j=4;j<=next;++j) {
            if (!allowed(h,j)) continue;
            int next1=std::max(next,j+1);
            Mask p=A.M[i]^bit(h)^bit(j);
            if (i<s) {
                A.L.push_back({p}); self(self,i+1,next1); A.L.pop_back();
                continue;
            }
            for (int b=0;b<4;++b) for (int u=4;u<=next1;++u) {
                if (!allowed(b,u) || (b==h)==(u==j)) continue;
                if (std::pair{h,j}>std::pair{b,u}) continue;
                Mask q=A.M[i]^bit(b)^bit(u);
                A.L.push_back({p,q});
                self(self,i+1,std::max(next1,u+1));
                A.L.pop_back();
            }
        }
    };
    visit(visit,0,4+m);
    std::cout << "Owners " << m << ", singles " << s << ": "
        << stats.raw-before.raw << " raw, " << stats.failed-before.failed
        << " failed, " << stats.forms-before.forms << " forms, "
        << stats.kept-before.kept << " designated\n";
}
// If an observed two-row list at a rich position must turn out to
// be longer, it suffices to add one row. A private row elsewhere
// cannot touch three private rows at this position.
bool finish(Record& A) {
    if (gains(A,~Mask{0})) return true;
    for (size_t i=0;i<A.M.size();++i) if (A.L[i].size()==2) {
        bool lost=false;
        for (size_t j=0;j<A.M.size();++j) if (i!=j)
            for (Mask p:A.L[j])
                if (touch(p,A.L[i][0]) && touch(p,A.L[i][1])) lost=true;
        if (!lost) continue;
        Mask U=A.M[i], support=A.support();
        support|=fresh(support);
        for (Mask x:bits(U)) for (Mask y:bits(support^U)) {
            Mask Q=U^x^y;
            if (contains(A.L[i],Q) || !is_private(Q,i,A.M)) continue;
            if (!touch(Q,A.L[i][0]) || !touch(Q,A.L[i][1])) continue;
            ++stats.additions;
            A.L[i].push_back(Q);
            if (!selection(A,A.given[0]) && !selection(A,A.given[1]) &&
                gains(A,A.singles())) {
                ++stats.fuller;
                if (finish(A)) return true;
            }
            A.L[i].pop_back();
        }
    }
    return false;
}
// The marked singles of two initial records coincide. Identify equal
// representatives. A shared single retains its unique private row.
// At shared rich owners take the union of the observed lists.
struct Overlap {
    const Record& A;
    const Record& B;
    std::array<Mask,32> image{};
    Mask move(Mask value) const {
        Mask result=0;
        for (;value;value&=value-1) result|=image[std::countr_zero(value)];
        return result;
    }
    void assign(Mask x,Mask y) {
        require(size(x)==1 && size(y)==1,"point map");
        image.at(std::countr_zero(x))=y;
    }
    void check() const {
        ++stats.joints;
        Mask T=A.given[0], R=move(B.given[0]);
        require((A.M[0]&~T)!=(A.M[0]&~R),"directions coincide");
        // Early packing and privacy filters, including the first list
        // of a possible common owner, which may coincide with B's.
        for (size_t i=1;i<B.M.size();++i) {
            Mask U=move(B.M[i]);
            for (size_t j=1;j<A.M.size();++j)
                if (U!=A.M[j] && (touch(U,A.M[j]) || !avoids(U,A.L[j]))) return;
        }
        Record C=A;
        C.given.push_back(R);
        for (size_t i=1;i<B.M.size();++i) {
            Mask U=move(B.M[i]);
            size_t j=std::find(C.M.begin(),C.M.end(),U)-C.M.begin();
            if (j==C.M.size()) {
                C.M.push_back(U);
                C.L.emplace_back();
            } else {
                if ((C.L[j].size()==1)!=(B.L[i].size()==1)) return;
                if (C.L[j].size()==1 && C.L[j][0]!=move(B.L[i][0])) return;
            }
            for (Mask p:B.L[i]) add(C.L[j],move(p));
        }
        if (size(owners(T,C.M))!=int(A.M.size()) ||
            size(owners(R,C.M))!=int(B.M.size()) || !C.proper()) return;
        ++stats.proper;
        if (selection(C,T) || selection(C,R) || !gains(C,C.singles())) return;
        ++stats.weak;
        if (finish(C)) throw std::logic_error("surviving different directions");
    }
    void place(Mask left,Mask old,Mask support) {
        if (!left) { check(); return; }
        Mask x=left&-left;
        for (Mask targets=old|fresh(support);targets;targets&=targets-1) {
            Mask y=targets&-targets;
            assign(x,y);
            place(left^x,old&~y,support|y);
        }
    }
    void run() {
        Mask U=A.M[0], P=A.L[0][0], V=B.M[0], Q=B.L[0][0];
        Mask first=A.support(), second=B.support();
        assign(V&~Q,U&~P);
        assign(Q&~V,P&~U);
        Rows a=bits(U&P), b=bits(V&Q);
        do {
            for (size_t i=0;i<3;++i) assign(b[i],a[i]);
            if (move(V&~B.given[0])==(U&~A.given[0])) continue;
            place(second&~(V|Q),first&~(U|P),first);
        } while (std::next_permutation(a.begin(),a.end()));
    }
};
void run() {
    std::vector<Record> designated;
    for (int m:{3,4}) for (int s=0;s<m;++s) generate(m,s,designated);
    std::cout << "Designations " << designated.size() << ", candidates "
        << stats.labels << ", neighbor trials " << stats.extensions
        << ", different directions " << stats.other << '\n';
    for (size_t i=0;i<designated.size();++i)
        for (size_t j=i;j<designated.size();++j)
            Overlap{designated[i],designated[j]}.run();
    std::cout << "Overlaps " << stats.joints << ", proper " << stats.proper
        << ", preliminary survivors " << stats.weak << '\n'
        << "Extra private rows " << stats.additions << ", accepted "
        << stats.fuller << ", final survivors 0\n";
}
} // namespace requests
