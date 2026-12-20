#pragma once
#include "rows.hpp"
#include <iterator>

// A point is identified by the set of rows in which it occurs.
// Nested vectors give an isomorphism test with the row order fixed.
struct View {
    Rows key;
    Rows labels;
};
View view(const Rows& M,const Rows& P) {
    std::vector<std::pair<Row,Row>> z;
    for(Row x:points(united(M)|united(P))) {
        Row mask=0;
        for(size_t i=0;i<M.size();++i) {
            if(M[i]&x)mask|=bit(2*i);
            if(P[i]&x)mask|=bit(2*i+1);
        }
        z.emplace_back(mask,x);
    }
    std::sort(z.begin(),z.end());
    View t;
    for(auto [mask,x]:z) {
        t.key.push_back(mask);t.labels.push_back(x);
    }
    return t;
}
Rows key(Rows M,Rows P) {
    Rows a=view(M,P).key;
    if(M.size()==3) {
        std::swap(M[1],M[2]);std::swap(P[1],P[2]);
        a=std::min(a,view(M,P).key);
    }
    return a;
}
struct Type {
    std::string name;
    Rows M,P;
    Lists minimal;
    size_t exact,pos;
};
const std::vector<Type> types{
    {"B",rows("0123 0156"),rows("0124 0145"),
      {rows("0136"),rows("0126 0135")},3,4},
    {"A",rows("0123 0345"),rows("0124 0145"),
      {rows("0235"),rows("0135 0234")},3,4},
    {"B-star",rows("0123 0156 0178"),rows("0124 0145 0147"),
      {rows("0126 0128 0135 0137 0158 0167")},8,39},
    {"B-top",rows("0123 0156 0257"),rows("0124 0145 0245"),
      {rows("0126 0127 0135 0157 0235 0256")},2,2},
    {"mixed",rows("0123 0156 0346"),rows("0124 0145 0246"),
      {rows("0125 0126 0134 0135 0136 0146 0234 0236")},1,2},
    {"A-triangle",rows("0123 0345 1346"),rows("0124 0145 0146"),
      {rows("0135 0136 0234 0346 1234 1345")},2,2},
    {"mixed2",rows("0123 0156 0347"),rows("0124 0145 0247"),
      {rows("0126 0134 0135 0237")},0,6},
    {"mixed3",rows("0123 0156 2346"),rows("0124 0145 0246"),
      {rows("0126 0135 0236 1234")},0,6},
    {"B-path",rows("0123 0156 0278"),rows("0124 0145 0247"),
      {rows("0126 0128 0135 0237")},0,4}
};
struct Rule {Rows names,forced;};
std::map<Rows,Rule> rules;
Rows sorted(Rows v) {
    std::sort(v.begin(),v.end());
    return v;
}
Lists minimal(Lists all) {
    Lists r;
    for(const Rows& A:all) {
        bool ok=true;
        for(const Rows& B:all)
            if(B.size()<A.size() && std::includes(A.begin(),A.end(),B.begin(),B.end())) {
                ok=false;break;
            }
        if(ok)r.push_back(A);
    }
    std::sort(r.begin(),r.end());return r;
}
Lists admitted(const Rows& M,const Rows& P,bool exact) {
    Rows E=shared(M),F=M;
    F.insert(F.end(),P.begin(),P.end());
    Lists accepted;
    for(Row mask=0;mask<bit(E.size());++mask) {
        Rows G=F,D;
        for(size_t i=0;i<E.size();++i)if(mask&bit(i)) {
            G.push_back(E[i]);D.push_back(E[i]);
        }
        if(residuals(G,int(M.size()),exact))accepted.push_back(sorted(D));
    }
    return accepted;
}
void verify_tables() {
    const Row U=row("0123"),P=row("0124"),ambient=bit(9)-1;
    std::vector<std::pair<Row,Row>> neighbors;
    for(Row p:points(P))for(Row q:points(ambient^P)) {
        Row Q=P^p^q;
        for(Row a:points(Q))for(Row b:points(ambient^Q)) {
            Row V=Q^a^b;
            if(size(V&U)==2 && valid({U,V},{P,Q}))neighbors.emplace_back(V,Q);
        }
    }
    check(neighbors.size()==60,"neighbor count");
    std::map<Rows,Pattern> patterns;
    for(auto [V,Q]:neighbors) {
        Rows m{U,V},p{P,Q};
        patterns[key(m,p)]={m,p};
    }
    check(patterns.size()==2,"pairs");
    for(auto [V,Q]:neighbors)for(auto [W,R]:neighbors) {
        Rows m{U,V,W},p{P,Q,R};
        if(valid(m,p))patterns[key(m,p)]={m,p};
    }
    check(patterns.size()==16,"triples");
    std::map<Rows,Type> wanted;
    for(auto t:types) {
        Rows k=key(t.M,t.P);
        check(!wanted.contains(k) && patterns.contains(k),"normal form");
        wanted[k]=t;
    }
    int rejected=0;
    for(auto& [k,r]:patterns) {
        if(wanted.contains(k))continue;
        check(admitted(r.first,r.second,false).empty(),"unexpected normal form");
        ++rejected;
    }
    check(rejected==7,"rejected patterns");
    std::cout<<"Neighbors "<<neighbors.size()<<", normal forms 2+14, rejected "<<rejected<<'\n';
    for(auto t:types) {
        Lists cur=admitted(t.M,t.P,false),ex=admitted(t.M,t.P,true);
        check(cur.size()==t.pos && ex.size()==t.exact,"completion counts "+t.name);
        Lists called;
        for(auto D:t.minimal)called.push_back(sorted(D));
        std::sort(called.begin(),called.end());
        Lists weak=called;
        if(t.name=="B-star") {
            for(const auto& v:{"0126 0128 0135 0137 0168","0126 0135 0138 0158 0167",
                               "0128 0136 0137 0158 0167"})
                weak.push_back(sorted(rows(v)));
            std::sort(weak.begin(),weak.end());
        }
        if(t.name=="mixed") weak={sorted(rows("0125 0126 0134 0135 0136 0234 0236"))};
        check(minimal(cur)==weak && (ex.empty()||minimal(ex)==called),
              "minimal lists "+t.name);
        std::cout<<t.name<<" exact "<<ex.size()<<", radius two "<<cur.size()<<'\n';
        if(t.M.size()!=3)continue;
        for(int flip=0;flip<2;++flip) {
            View v=view(t.M,t.P);
            Rows always=cur.at(0);
            for(auto& d:cur) {
                Rows tmp;
                std::set_intersection(always.begin(),always.end(),d.begin(),d.end(),
                                      std::back_inserter(tmp));
                always=tmp;
            }
            rules[v.key]={v.labels,always};
            std::swap(t.M[1],t.M[2]);std::swap(t.P[1],t.P[2]);
        }
    }
}

// Apply every three-position implication to positions whose
// original representative has exactly one private row.
bool force(const Rows& M,const Rows& P,Rows& F) {
    if(!valid(M,P))return false;
    F=M;
    for(Row p:P)insert(F,p);
    for(size_t i=0;i<M.size();++i) {
        std::vector<size_t> nb;
        for(size_t j=0;j<M.size();++j)if(i!=j && touch(P[i],P[j])) {
            if(size(M[i]&M[j])!=2)return false;
            for(size_t k:nb) {
                View v=view({M[i],M[j],M[k]},{P[i],P[j],P[k]});
                auto it=rules.find(v.key);
                if(it==rules.end())return false;
                for(Row r:it->second.forced) {
                    Row x=0;
                    for(size_t h=0;h<v.labels.size();++h)
                        if(r&it->second.names[h])x|=v.labels[h];
                    check(size(x)==4,"row outside the template");
                    for(size_t h=0;h<M.size();++h)
                        if(h!=i && h!=j && h!=k && touch(x,M[h]))return false;
                    insert(F,x);
                }
            }
            nb.push_back(j);
        }
    }
    return true;
}

Rows exact_mixed(const Type& t) {
    check(t.name=="mixed","mixed line expected");
    Lists ex=admitted(t.M,t.P,true);
    check(ex.size()==1,"unique mixed support");
    Rows F=t.M;
    for(Row x:t.P)insert(F,x);
    for(Row x:ex.front())insert(F,x);
    return F;
}
