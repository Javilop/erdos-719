#pragma once
#include "local_force.hpp"
namespace demands {
struct Demand {
    Row e,t,v,d,b,a,f,z;
    bool book;
    Row V() const{return a|b|t|d;}
    Row J() const{return d|e|t|v;}
    Row K() const{return book?a|t|v|z:a|d|v|f;}
    Row PJ()const{return e|b|t|v;}
    Row PK()const{return book?a|t|f|z:a|d|e|f;}
    Rows pv()const{return {a|b|t|e,book?a|b|t|f:a|b|d|e};}
    Row X()const{return d|a|t|v;}
    Rows m()const{return {V(),J(),K()};}
    Lists p()const{return {pv(),{PJ()},{PK()}};}
};
Demand canonical(bool book) {
    return {bit(4),bit(0),bit(6),bit(3),bit(1),bit(2),bit(5),bit(7),book};
}
// Compare full private lists up to simultaneous relabeling of points
// and permutation of positions. X is distinguished.
bool equivalent(const Demand& d,Row X,const Rows& M,const Lists& P) {
    Row B=united(M)|X;
    for(const Rows& Q:P)B|=united(Q);
    Row A=united(d.m())|united(d.pv())|d.PJ()|d.PK();
    if(size(A)!=size(B))return false;
    Rows a=points(A),b=points(B);
    do {
        auto ren=[&](Row r){
            Row z=0;
            for(size_t i=0;i<a.size();++i)if(a[i]&r)z|=b[i];
            return z;
        };
        if(ren(d.X())!=X)continue;
        bool ok=true;
        Rows V=d.m();
        Lists L=d.p();
        for(size_t i=0;i<V.size();++i){
            auto j=std::find(M.begin(),M.end(),ren(V[i]));
            if(j==M.end()){ok=false;break;}
            Rows Q=P[j-M.begin()];
            if(Q.size()!=L[i].size()){ok=false;break;}
            for(Row r:L[i])if(!std::count(Q.begin(),Q.end(),ren(r)))ok=false;
        }
        if(ok)return true;
    }while(std::next_permutation(b.begin(),b.end()));
    return false;
}
void require_X(Row X,const Rows& M,const Lists& P) {
    Rows E=shared(M),F=M;
    for(auto& d:P)for(Row x:d)F.push_back(x);
    int count=0;
    for(Row mask=0;mask<bit(E.size());++mask) {
        Rows Y=F;
        for(size_t i=0;i<E.size();++i)if(mask&bit(i))Y.push_back(E[i]);
        if(residuals(Y,int(M.size()),false)) {
            ++count;
            check(std::find(Y.begin(),Y.end(),X)!=Y.end(),"possible fourth owner");
        }
    }
    check(count>0,"no local completion");
}
inline std::array<int,2> count{};
void record(Row X,const Rows& M,const Lists& P) {
    require_X(X,M,P);
    bool top=equivalent(canonical(false),X,M,P);
    bool book=equivalent(canonical(true),X,M,P);
    check(top!=book,"unrecognized exceptional triple");
    ++count[book];
    std::cout<<"Special request "<<(book?"book":"top")<<'\n';
}
void test_neighbor(const Demand& D){
    int trials=0,local=0,gain=0,remaining=0;
    Row P=D.PJ(),B=D.J();
    Row ground=united(D.m())|united(D.pv())|D.PK()|P|row("89");
    for(Row i:points(P))for(Row j:points(ground^P)){
        Row Q=P^i^j;
        for(Row k:points(Q))for(Row t:points(ground^Q)){
            Row A=Q^k^t;
            if(size(A&B)!=2)continue;
            ++trials;
            Rows M=D.m(); M.push_back(A);
            Lists L=D.p(); L.push_back({Q});
            Rows F={D.X()},chosen;
            if(touch(A,D.X())||!local::forced(M,L,F))continue;
            ++local;
            if(local::augment2(F,5,chosen)){++gain;continue;}
            ++remaining;
            std::cout<<"NEW NEIGHBOR: "<<show(M)<<" P="<<show(Q)<<" F="<<show(F)<<'\n';
        }
    }
    check(remaining==0,"neighbor at a designated single");
    std::cout<<"Neighbor (book, trials, survivors, gains, left): "<<D.book<<" "<<trials<<" "<<local<<" "<<gain<<" "<<remaining<<'\n';
}
void sameJ(const Demand&D, bool book){
    const Row E=D.J()&D.PJ(), A=(united(D.m())|united(D.pv())|D.PK()|D.PJ()|row("89A"))&~(D.J()|D.PJ());
    int trials=0,s1=0,s2=0,local=0,gain=0,remaining=0;
    for(Row e:points(E^D.e))for(Row t:points(E^e))
        for(Row a:points(A))for(Row f:points(A^a))for(Row z:points(book?A^a^f:bit(31))){
            Demand D2={e,t,E^e^t,D.d,D.b,a,f,z,book};
            ++trials;
            Rows M=D.m();Lists L=D.p();
            bool valid=true;
            auto add=[&](Row u,Rows priv){
                for(size_t i=0;i<M.size();++i)if(u==M[i]){
                    if(std::set<Row>(priv.begin(),priv.end())!=std::set<Row>(L[i].begin(),L[i].end()))valid=false;
                    return;
                }
                M.push_back(u);L.push_back(priv);
            };
            add(D2.V(),D2.pv());add(D2.K(),{D2.PK()});
            if(!valid)continue;
            ++s1;
            auto compatible_X=[&](const Demand& x){
                for(Row u:M)if(u!=x.V()&&u!=x.J()&&u!=x.K()&&touch(u,x.X()))return false;
                return true;
            };
            if(!compatible_X(D)||!compatible_X(D2))continue;
            ++s2;
            Rows F={D.X()};insert(F,D2.X());Rows chosen;
            if(!local::forced(M,L,F))continue;
            ++local;
            if(local::augment2(F,M.size()+1,chosen)){++gain;continue;}
            ++remaining;
            if(remaining<=5)std::cout<<"NEW J: "<<show(M)<<" X Y="<<show(D.X())<<" "<<show(D2.X())<<" F="<<show(F)<<'\n';
        }
    check(remaining==0,"inconsistent directions at a designated single");
    std::cout<<"Shared (books, trials, merged, owner test, survivors, gains, left): "<<D.book<<" "<<book<<" "<<trials<<" "<<s1<<" "<<s2<<" "<<local<<" "<<gain<<" "<<remaining<<'\n';
}
void run(){
    check(count[0]==1&&count[1]==1,"special requests");
    for(bool b:{false,true}){
        Demand D=canonical(b);
        test_neighbor(D);
        for(bool c:{false,true})sameJ(D,c);
    }
}

}
