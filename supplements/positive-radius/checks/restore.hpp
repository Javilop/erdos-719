#pragma once
#include "tables.hpp"
#include "local_force.hpp"

namespace restore {
const Row X=row("0136");
bool extend(const Rows& pool,int need,Rows& picked,size_t start=0) {
    if(!need)return true;
    for(size_t i=start;i+size_t(need)<=pool.size();++i)
        if(compatible(pool[i],picked)) {
            picked.push_back(pool[i]);
            bool done=extend(pool,need-1,picked,i+1);
            picked.pop_back();
            if(done)return true;
        }
    return false;
}
bool augment(const Rows& F,int m,Rows picked={X}) {
    return packing(picked)&&extend(F,m,picked);
}
enum class Kind {simple,solitary,rich};
struct Extra {Row rep;Kind kind;Rows options;};
std::vector<Extra> alternatives(Row w,size_t i,const Rows& M,const Rows& P,Row universe) {
    std::vector<Extra> L;
    Rows choices;
    for(Row a:points(w&X))for(Row b:points(universe&~(X|w))) {
        Row q=w^a^b;
        if(!is_private(q,i,M))continue;
        if(!touch(q,P[0])&&!touch(q,P[1])) {
            L.push_back({w,Kind::simple,{q}});
            if(M.size()==4 && is_private((w^a)|(X&~w),i,M))
                L.push_back({w,Kind::solitary,{q}});
        }
        for(Row p:choices)if(touch(p,q))L.push_back({w,Kind::rich,{p,q}});
        choices.push_back(q);
    }
    return L;
}
struct Record {
    std::uint64_t total=0,gain=0,ruled=0,pinned=0,retested=0,lists=0;
};
bool possible_supplements(const Rows& simple,const Rows& priv,const Rows& pool,
                          const Extra& r,Record& count) {
    // At this point the extras are one rich and one simple position.
    check(simple.size()==4 && priv.size()==4 && r.kind==Kind::rich,"supplement type");
    Rows M=simple;
    M.push_back(r.rep);
    Row used=united(M)|united(priv)|united(r.options)|X;
    const Row fresh=bit(16);
    check(!(used&fresh),"fresh point");
    Rows more;
    for(Row a:points(r.rep))for(Row b:points((used|fresh)^r.rep)) {
        Row t=r.rep^a^b;
        if(!is_private(t,M.size()-1,M) || t==r.options[0] || t==r.options[1])continue;
        if(!touch(t,r.options[0]) || !touch(t,r.options[1]))continue;
        if(augment(pool,3,{X,t,priv.back()}))continue;
        check(!(t&fresh),"an unbounded fresh tip survived");
        more.push_back(t);
    }
    for(Row extra=0;extra<bit(more.size());++extra) {
        ++count.lists;
        Rows L=r.options;
        for(size_t i=0;i<more.size();++i) if(extra&bit(i))L.push_back(more[i]);
        Lists D;
        for(Row p:priv)D.push_back({p});
        D.push_back(L);
        Rows G={X};
        if(local::forced(M,D,G))return true;
    }
    return false;
}
void evaluate(const Type& t,const Rows& pool,const std::vector<Extra>& E,Record& count) {
    Rows M=t.M,P=t.P;
    Rows at{X};

    const Extra* rich=nullptr;
    int richCount=0;
    for(const auto& z:E) {
        if(z.kind==Kind::simple) {
            if(!compatible(z.options.at(0),at))return;
            at.push_back(z.options.at(0));
            M.push_back(z.rep);
            P.push_back(z.options.at(0));

        }else {
            rich=&z;
            ++richCount;
        }
    }
    ++count.total;
    auto ready=[&](auto&& self,size_t i)->bool {
        if(i==E.size())return extend(pool,3,at);
        if(E[i].kind==Kind::simple)return self(self,i+1);
        for(Row q:E[i].options)if(compatible(q,at)) {
            at.push_back(q);
            bool ok=self(self,i+1);
            at.pop_back();
            if(ok)return true;
        }
        return false;
    };
    if(ready(ready,0)) {++count.gain;return;}
    Rows F;
    if(!force(M,P,F)) {++count.ruled;return;}
    for(const auto& z:E)if(z.kind!=Kind::simple) {
        if(!compatible(z.rep,F)) {++count.ruled;return;}
        for(Row q:z.options)for(size_t i=0;i<M.size();++i)
            if(touch(q,P[i]) && size(z.rep&M[i])!=2) {
                ++count.ruled;return;
            }
    }
    if(!richCount && augment(F,int(M.size()))) {++count.gain;return;}
    if(t.name=="mixed3") {
        check(E.size()==1 && E[0].kind==Kind::simple,"mixed extra owner");
        Row z=E[0].rep&~row("136");
        check(size(z)==1 && E[0].options[0]==(row("134")|z),"mixed extra private");
        ++count.pinned;
        return;
    }
    check(t.name=="B-path","unexpected top");
    for(const auto& z:E) {
        if(z.rep==row("1368")&&std::find(z.options.begin(),z.options.end(),row("1268"))!=z.options.end()) {
            ++count.pinned;return;
        }
    }
    if(richCount==1 && rich&&rich->kind==Kind::rich && M.size()==4) {
        ++count.retested;
        if(!possible_supplements(M,P,pool,*rich,count)) {
            ++count.ruled;return;
        }
    }
    throw std::logic_error("unhandled extra owner "+show(M)+" P "+show(P));
}
void run() {
    for(const auto& t:types)if(t.name=="B-top"||t.name=="B-path"||t.name=="mixed3") {
        Rows pool;
        check(force(t.M,t.P,pool),"central group");
        Record count;
        evaluate(t,pool,{},count);
        Row ground=united(pool)|row("9A");
        auto build=[&](const Rows& W) {
            Rows M=t.M;
            for(Row w:W) {
                if(!compatible(w,pool)||!compatible(w,M))return;
                M.push_back(w);
            }
            Row universe=united(pool)|united(W)|row("BCDE");
            auto L=alternatives(W[0],3,M,t.P,universe);
            if(W.size()==1)for(const auto& a:L)evaluate(t,pool,{a},count);
            else {
                auto Q=alternatives(W[1],4,M,t.P,universe);
                for(const auto& a:L)for(const auto& b:Q)evaluate(t,pool,{a,b},count);
            }
        };
        for(Row x:points(ground&~X)) {
            build({row("036")|x});
            build({row("136")|x});
            for(Row y:points(ground&~X))build({row("036")|x,row("136")|y});
        }
        check(count.total==count.gain+count.ruled+count.pinned,"unaccounted cases");
        if(t.name=="B-top")check(count.pinned==0,"top outcome");

        std::cout<<"Additional owners "<<t.name<<": "<<count.total<<", augmented "<<count.gain
                 <<", local exclusions "<<count.ruled<<", forced owner "<<count.pinned
                 <<", local retests "<<count.retested<<", full lists "<<count.lists<<'\n';
    }
}
}
