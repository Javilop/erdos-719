#pragma once
// Special requests in arbitrary rank. Adapted from the four-set tests
// in Javi Lopez, positive-radius, checks/demands.hpp.
// Copyright (c) 2026 Javi Lopez. MIT, see ../LICENSE.
#include "locally.hpp"
namespace requests {
struct Request {
    Mask d,b,e,v,S,a,f,z,p;
    bool book;
    Mask V() const { return a|b|S|d; }
    Mask J() const { return d|e|S|v; }
    Mask T() const { return d|a|S|v; }
    Mask K() const { return book ? T()^d^z : T()^p^f; }
    Mask PJ() const { return J()^d^b; }
    Mask PK() const { return K()^v^(book ? f : e); }
    Rows privates() const { return {V()^d^e,book ? V()^d^f : V()^p^e}; }
    Rows M() const { return {V(),J(),K()}; }
    Lists lists() const { return {privates(),{PJ()},{PK()}}; }
    Mask support() const { return united(M())|united(privates())|PK()|PJ(); }
    void check() const {
        require(size(S)==k-3 && (book || (p&S)),"passive symbols");
        require(size(support())==k+(book ? 4 : 3),"request support");
        require(valid(M(),lists()),"invalid request");
        for (Mask u:M()) require(touch(T(),u),"lost owner");
        for (const Rows& list:lists()) require(avoids(T(),list),"lost option");
    }
};
Request initial(bool book) {
    Mask S=bit(0);
    for (int j=4; j<k; ++j) S |= bit(j+4);
    Request D={bit(3),bit(1),bit(4),bit(6),S,bit(2),bit(5),bit(7),bit(0),book};
    D.check();
    return D;
}
struct Record {
    int trials=0,local=0,gain=0,coincident=0,extra=0;
    void print() const {
        std::cout << " " << trials << " " << local << " " << gain << " "
                  << coincident << " " << extra << '\n';
        require(local==gain+coincident+extra,"unaccounted local case");
    }
};
// The two possible conclusions for every surviving simple neighbor.
// Either it uses the intended direction e at J, or its representative
// removes two passive elements and the edge has type A.
bool classify(const Request& D, Mask U, Mask P, Record& c) {
    if ((P & ~U)==D.b && (D.PJ() & ~P)==D.e) {
        ++c.coincident;
        return true;
    }
    Mask removed=D.J() & ~U;
    if (!D.book && size(removed)==2 && !(removed & ~(D.S ^ D.p)) &&
        U==(D.J() ^ removed ^ D.a ^ D.b) &&
        (U & ~P)==D.d && size(P & ~U)==1 && ((P & ~U) & removed)) {
        ++c.extra;
        return true;
    }
    return false;
}
void neighbor(bool book) {
    Request D=initial(book);
    Record c;
    Mask all=D.support()|bit(k+4)|bit(k+5);
    for (Mask i:bits(D.PJ())) for (Mask x:bits(all^D.PJ())) {
        Mask P=D.PJ()^i^x;
        for (Mask j:bits(P)) for (Mask y:bits(all^P)) {
            Mask U=P^j^y;
            if (size(U&D.J())!=k-2) continue;
            ++c.trials;
            Rows M=D.M(); M.push_back(U);
            Lists L=D.lists(); L.push_back({P});
            Rows F={D.T()};
            if (touch(U,D.T()) || !refine(M,L,F)) continue;
            ++c.local;
            if (has_packing(F,5)) { ++c.gain; continue; }
            require(classify(D,U,P,c),"unrecognized simple neighbor");
        }
    }
    require(c.coincident==4 && c.extra==(!book && k==6 ? 2 : 0),"neighbor tally");
    std::cout << "neighbor " << k << " " << (book ? "B" : "T");
    c.print();
}
void same_position(bool book,bool book2) {
    Request D=initial(book);
    Mask H=D.J()&D.PJ();
    Mask outside=(D.support()|bit(k+4)|bit(k+5)|bit(k+6)) & ~(D.J()|D.PJ());
    Record c;
    // Bit 31 is just a single dummy value for an unused parameter.
    for (Mask e:bits(H^D.e)) for (Mask v:bits(H^e))
    for (Mask p:bits(book2 ? bit(31) : (H^e^v)))
    for (Mask a:bits(outside)) for (Mask f:bits(outside^a))
    for (Mask z:bits(book2 ? (outside^a^f) : bit(31))) {
        ++c.trials;
        Request E={D.d,D.b,e,v,H^e^v,a,f,z,p,book2};
        E.check();
        Rows M=D.M(); Lists L=D.lists();
        bool ok=true;
        auto merge=[&](Mask u,Rows priv) {
            for (size_t i=0; i<M.size(); ++i) if (u==M[i]) {
                if (std::set<Mask>(priv.begin(),priv.end())!=
                    std::set<Mask>(L[i].begin(),L[i].end())) ok=false;
                return;
            }
            M.push_back(u);
            L.push_back(priv);
        };
        merge(E.V(),E.privates()); merge(E.K(),{E.PK()});
        for (Request R:{D,E}) for (Mask u:M)
            if (u!=R.V() && u!=R.K() && u!=R.J() && touch(R.T(),u)) ok=false;
        if (!ok) continue;
        Rows F={D.T()}; add(F,E.T());
        if (!refine(M,L,F)) continue;
        ++c.local;
        require(has_packing(F,M.size()+1),"two different directions at one single");
        ++c.gain;
    }
    std::cout << "two " << k << " " << (book ? "B" : "T") << (book2 ? "B" : "T");
    c.print();
}
void run() {
    std::cout << "Search rank type trials local gains same-direction extra-A\n";
    for (k=4; k<=7; ++k) for (bool b:{false,true}) {
        if (k<=6) neighbor(b);
        for (bool c:{false,true}) same_position(b,c);
    }
}
} // namespace requests
