#pragma once
// The center and neighbor forms are from Javi Lopez, positive-radius,
// Table 1 and checks/tables.hpp. The accepted completions here use
// sequential moves, with new counts and an alternative in Mixed III.
// Copyright (c) 2026 Javi Lopez. MIT, see ../LICENSE.
#include "locally.hpp"
namespace patterns {
struct Form {
    Rows M,P;
    bool valid() const {
        if (!packing(M)) return false;
        for (size_t i=0; i<M.size(); ++i)
            if (!is_private(P[i],i,M)) return false;
        return true;
    }
    // Incidences of the points with ordered representatives and private rows.
    Rows incidence() const {
        Rows result;
        for (Mask x : bits(united(M)|united(P))) {
            Mask code=0;
            for (size_t i=0; i<M.size(); ++i) {
                if (x & M[i]) code |= bit(2*i);
                if (x & P[i]) code |= bit(2*i+1);
            }
            result.push_back(code);
        }
        std::sort(result.begin(),result.end());
        return result;
    }
    Rows key() const {
        Rows first = incidence();
        if (M.size()==2) return first;
        Form copy=*this;
        std::swap(copy.M[1],copy.M[2]);
        std::swap(copy.P[1],copy.P[2]);
        return std::min(first,copy.incidence());
    }
};
struct Entry {
    std::string name;
    Form form;
    size_t count;
    Rows mandatory;
    Rows alternative;
};
const std::vector<Entry> table{
    {"B",{rows("0123 0156"),rows("0124 0145")},6,{},{}},
    {"A",{rows("0123 0345"),rows("0124 0145")},6,{},{}},
    {"B star",{rows("0123 0156 0178"),rows("0124 0145 0147")},137,{},{}},
    {"B top",{rows("0123 0156 0257"),rows("0124 0145 0245")},2,
        rows("0126 0127 0135 0157 0235 0256"),{}},
    {"Mixed I",{rows("0123 0156 0346"),rows("0124 0145 0246")},2,rows("0126 0234"),{}},
    {"A triangle",{rows("0123 0345 1346"),rows("0124 0145 0146")},2,
        rows("0135 0136 0234 0346 1234 1345"),{}},
    {"Mixed II",{rows("0123 0156 0347"),rows("0124 0145 0247")},10,rows("0134 0237"),{}},
    {"Mixed III",{rows("0123 0156 2346"),rows("0124 0145 0246")},10,{},
        rows("0236 1236")},
    {"B path",{rows("0123 0156 0278"),rows("0124 0145 0247")},4,
        rows("0126 0128 0135 0237"),{}}
};
size_t count(const Form& t, const Rows& must, const Rows& alternatives,
             bool mixed_two=false) {
    Rows E=shared(t.M), F=t.M;
    F.insert(F.end(),t.P.begin(),t.P.end());
    size_t accepted=0;
    for (Mask mask=0; mask<bit(E.size()); ++mask) {
        Rows G=F;
        for (size_t i=0; i<E.size(); ++i) if (mask & bit(i)) G.push_back(E[i]);
        if (!checked(G,t.M.size())) continue;
        ++accepted;
        for (Mask r : must) require(contains(G,r),"missing forced row");
        if (mixed_two) {
            require((contains(G,word("0125")) && contains(G,word("0136"))) ||
                    (contains(G,word("0126")) && contains(G,word("0135"))),
                    "missing both Mixed II pairs");
        }
        if (!alternatives.empty()) {
            bool yes=false;
            for (Mask r : alternatives) if (contains(G,r)) yes=true;
            require(yes,"missing all alternatives");
        }
    }
    return accepted;
}
void run() {
    k=4;
    Mask U=word("0123"), P=word("0124"), ambient=bit(9)-1;
    std::vector<std::pair<Mask,Mask>> neighbors;
    for (Mask p:bits(P)) for (Mask q:bits(ambient^P)) {
        Mask Q=P^p^q;
        for (Mask a:bits(Q)) for (Mask b:bits(ambient^Q)) {
            Mask V=Q^a^b;
            Form t{{U,V},{P,Q}};
            if (size(U&V)==2 && t.valid()) neighbors.emplace_back(V,Q);
        }
    }
    require(neighbors.size()==60,"neighbor count");
    std::map<Rows,Form> all;
    for (auto [V,Q]:neighbors) {
        Form t{{U,V},{P,Q}};
        all[t.key()]=t;
    }
    require(all.size()==2,"pairs");
    for (auto [V,Q]:neighbors) for (auto [W,R]:neighbors) {
        Form t{{U,V,W},{P,Q,R}};
        if (t.valid()) all[t.key()]=t;
    }
    require(all.size()==16,"triples");
    std::cout << "Neighbors 60, pair forms 2, triple forms 14\n";
    for (const auto& t:table) {
        require(t.form.valid() && all.erase(t.form.key())==1,"incorrect form");
        size_t got=count(t.form,t.mandatory,t.alternative,t.name=="Mixed II");
        require(got==t.count,"completion count");
        std::cout << t.name << " " << got << '\n';
    }
    require(all.size()==7,"excluded forms");
    for (const auto& [key,t] : all)
        require(count(t,{},{})==0,"unlisted pattern passed");
    std::cout << "Excluded forms " << all.size() << "\n";
}
} // namespace patterns
