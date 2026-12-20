// Local configurations for "One private step and face covers from rank five".
// Copyright (c) 2026 Javi Lopez. MIT, see ../LICENSE.
// Enumerate representatives by unconstrained one-point substitutions, then
// enumerate ALL subsets of locally shared rows. Packing obstructions are
// forbidden four-row sets, positivity is measured after actual changes.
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
using List = std::vector<Mask>;
using Lists = std::vector<List>;
using std::size_t;
using std::string;
constexpr int rank = 8;
constexpr Mask power(int n) { return Mask(1)<<n; }
constexpr Mask H=power(rank-1)-1,D=power(rank-1),E=power(rank);
constexpr Mask U=H|D,P=H|E, space=power(16)-1;
int weight(Mask v) { return std::popcount(v); }
bool touches(Mask a,Mask b){return weight(a&b)>=rank-1;}
void require(bool ok,const char* why){if(!ok)throw std::logic_error(why);}
List bits(Mask x){
    List v;for(;x;x&=x-1)v.push_back(x&-x);return v;
}
string name(Mask x){
    string s;
    for(auto b:bits(x))s+="0123456789ABCDEF"[std::countr_zero(b)];
    return s;
}
List changes(Mask x){
    List v;
    for(auto a:bits(x))for(auto b:bits(space^x))v.push_back(x^a^b);
    return v;
}
template<class Range>
Mask owners(Mask x,const Range& M){
    Mask o=0; for(size_t j=0;j<M.size();++j)if(touches(x,M[j]))o|=power(j);
    return o;
}
struct Spoke{
    Mask V,Q,R,T,G,L;
    Mask f,h,c,z,r;
    string kind;
    bool simple()const{return !R;}
    bool A()const{return kind[0]=='A';}
    bool top()const{return kind[1]=='T';}
    List priv()const{return R?List{Q,R}:List{Q};}
    string short_name()const{
        string s=kind;
        for(auto point:{f,h,c,z,r})s+=point?name(point):"-";
        return s;
    }
    void decode(){
        f=U&~T;h=H&~Q;c=Q&~P;
        require(weight(f)==1&&weight(h)==1&&weight(c)==1,"coordinates");
        if(Q&V&E){
            kind="A";
            require(f!=h&&Q==((H^h)|E|c)&&V==((U^h^f)|E|c),"A row");
            require(T==((U^f)|c)&&G==((U^f)|E)&&L==((U^h)|c),"A gains");
        }else{
            kind="B";
            z=V&~Q;
            require(weight(z)==1&&h==f&&Q==((H^f)|c|E)&&V==((H^f)|c|z),"B row");
            require(T==((U^f)|z)&&G==(H|z)&&L==((U^f)|c),"B gains");
            h=0;
        }
        if(!R){kind+="S";return;}
        if((R&~V)==(Q&~V)){
            kind+="T";r=V&~R;require((H&~(f|h)&r)!=0,"secondary deletion");
        }else{
            kind+="B";r=R&~V;require(!(r&(H|D|E|c|z)),"secondary tip");
        }
    }
};
std::vector<Spoke> spokes(){
    std::vector<Spoke> out;
    for(auto Q:changes(P))if(!touches(Q,U))for(auto V:changes(Q)){
        if(touches(V,P)||weight(U&V)!=rank-2)continue;
        Spoke s{};s.V=V;s.Q=Q;
        for(auto x:changes(V))if(touches(x,U)){
            Mask* place=nullptr;
            if(!touches(x,Q))place=touches(x,P)?&s.G:&s.T;
            else if(!touches(x,P))place=&s.L;
            if(place){require(!*place,"repeated neighbor");*place=x;}
        }
        require(s.T&&s.G&&s.L,"missing common neighbor");
        s.decode();out.push_back(s);
        for(auto R:changes(V))if(R!=Q&&touches(R,Q)&&!touches(R,U)&&!touches(R,s.T)){
            Spoke t=s;t.R=R;t.decode();out.push_back(t);
        }
    }
    return out;
}
List key(const Spoke& a,const Spoke& b){
    std::array<Mask,8> rows{U,P,a.V,a.Q,a.R,b.V,b.Q,b.R};
    List columns;
    for(auto p:bits(space)){
        Mask c=0;
        for(size_t i=0;i<rows.size();i++)if(rows[i]&p)c|=power(i);
        columns.push_back(c);
    }
    std::sort(columns.begin(),columns.end());
    return columns;
}
std::uint64_t all_subsets=0,surviving=0,expanded=0,base_scenes=0;
struct Family{
    std::array<Mask,3> M;
    std::array<List,3> L;
    List fixed,extra;
    Mask bound=0;
    List possible;
    Family(const Spoke& a,const Spoke& b,int at=-1,Mask more=0):
        M{U,a.V,b.V},L{List{P},a.priv(),b.priv()}{
        if(at>=0){L.at(at).push_back(more);++expanded;}
        else ++base_scenes;
        for(int i=0;i<3;i++){
            if(weight(owners(M[i],M))!=1)return;
            fixed.push_back(M[i]);
            for(auto q:L[i]){
                if(q==M[i]||owners(q,M)!=power(i))return;
                for(auto r:L[i])if(!touches(q,r))return;
                fixed.push_back(q);
            }
        }
        std::set<Mask> pool;
        for(auto x:M)for(auto y:changes(x))if(weight(owners(y,M))>=2)pool.insert(y);
        extra.assign(pool.begin(),pool.end());
        require(extra.size()<=12,"shared-row count");
        bound=power(extra.size());all_subsets+=bound;
        List all=fixed;
        all.insert(all.end(),extra.begin(),extra.end());
        // Mark every subset admitting four pairwise avoiding rows.
        std::vector<unsigned char> bad(bound);
        auto flag=[&](size_t i)->Mask{return i>=fixed.size()?power(i-fixed.size()):0;};
        for(size_t i=0;i<all.size();i++)
        for(size_t j=0;j<i;j++)if(!touches(all[i],all[j]))
        for(size_t k=0;k<j;k++)if(!touches(all[i],all[k])&&!touches(all[j],all[k]))
        for(size_t l=0;l<k;l++)if(!touches(all[i],all[l])&&!touches(all[j],all[l])&&!touches(all[k],all[l]))
            bad[flag(i)|flag(j)|flag(k)|flag(l)]=1;
        for(Mask i=1;i<bound;i<<=1)
            for(Mask j=0;j<bound;j++)if((j&i)&&bad[j^i])bad[j]=1;
        // Test actual post-change private lists at every original single.
        List demands;
        for(int i=0;i<3;i++)for(auto q:L[i])for(int j=0;j<3;j++)
        if(i!=j&&L[j].size()==1){
            auto next=post(i,q,j);
            if(!next)return;
            if(next!=~Mask(0))demands.push_back(next);
        }
        Mask compulsory=0;
        if(!a.simple()){
            if(owners(a.G,M)!=3)return;
            compulsory|=entry(a.G);
        }
        if(!b.simple()){
            if(owners(b.G,M)!=5)return;
            compulsory|=entry(b.G);
        }
        for(Mask S=0;S<bound;S++){
            if(bad[S]||(S&compulsory)!=compulsory)continue;
            bool ok=true;for(auto demand:demands)if(!(demand&S)){ok=false;break;}
            if(ok){possible.push_back(S);surviving++;}
        }
    }
    Mask post(int source,Mask q,int target)const{
        auto N=M;N[source]=q;
        auto good=[&](Mask y){return y!=N[target]&&owners(y,N)==power(target);};
        for(auto y:fixed)if(good(y))return ~Mask(0);
        Mask pool=0;for(size_t i=0;i<extra.size();i++)if(good(extra[i]))pool|=power(i);
        return pool;
    }
    Mask entry(Mask y)const{
        auto it=std::find(extra.begin(),extra.end(),y);
        require(it!=extra.end(),"missing expected row");
        return power(it-extra.begin());
    }
    bool pair(Mask S,Mask y,int endpoints)const{
        return int(owners(y,M))==endpoints&&(entry(y)&S)!=0;
    }
    bool adequate(Mask S,const Spoke& x)const{
        return pair(S,x.G,3);
    }
};
struct Audit{
    std::uint64_t total=0,mixed=0,pure=0,adequate=0,must=0,late=0,rescued=0,outer=0;
    std::map<string,int> histogram;
    void check(const Spoke& x,const Spoke& y){
        Family f(x,y);
        if(f.possible.empty())return;
        ++total;
        histogram[x.kind+" "+y.kind]++;
        if(x.A()!=y.A()){
            bool flip=!x.A();
            auto& a=flip?y:x;
            auto& b=flip?x:y;
            if(a.simple()){
                require(a.h!=b.f&&a.c==b.z,"simple mixed directions");return;
            }
            mixed++;
            require(!b.simple()&&weight(a.V&b.V)==rank-3,"rich mixed geometry");
            for(auto q:a.priv())for(auto r:b.priv())require(touches(q,r),"mixed losses");
            int at=a.top()?(flip?2:1):(flip?1:2);
            for(auto p:changes(f.M[at])){
                if(std::find(f.L[at].begin(),f.L[at].end(),p)!=f.L[at].end())continue;
                Family extended(x,y,at,p);
                require(extended.possible.empty(),"mixed extension");
            }
            return;
        }
        if(x.A()){
            require(x.f!=y.h&&x.h!=y.f,"A direction equals h");
            if(x.h!=y.h)return;
        }else if(x.z==y.z){
            require(x.simple()&&y.simple(),"B shared colour involving rich");return;
        }
        ++pure;bool review=false;
        for(auto S:f.possible){
            if(x.simple())require(!f.pair(S,x.T,3),"double survives");
            if(!f.adequate(S,x))continue;
            ++adequate;review=true;
            require(f.pair(S,y.G,5),"missing gain in second pair");
            if(y.simple())require(f.pair(S,y.L,5),"missing secondary row");
        }
        if(!review)return;
        ++must;
        require(!touches(x.T,y.G)&&!touches(x.Q,y.G),"gain incompatible");
        require(!touches(y.V,x.T),"helper owns target");
        if(!x.A())require(y.c!=x.z&&y.z!=x.c,"B crossed colours");
        auto partner=[&](Mask q){
            return q&&!touches(q,x.T)&&!touches(q,x.Q)&&!touches(q,y.G);
        };
        bool first=partner(y.Q);
        require(first==(!x.A()&&y.c!=x.c),"unexpected primary alternative");
        if(first||partner(y.simple()?y.L:y.R))return;
        require(!y.simple(),"simple helper without partner");
        require(touches(y.Q,x.Q)&&touches(y.R,x.Q),"observed helper survives");
        ++late;
        for(auto p:changes(y.V)){
            if(touches(p,x.Q)||p==y.Q||p==y.R)continue;
            Family extended(x,y,2,p);
            for(auto S:extended.possible)if(extended.adequate(S,x)){
                require(!touches(p,y.T)&&partner(p),"hidden partner fails");
                ++outer;
            }
        }
        Mask added=f.post(1,x.Q,2);
        for(auto S:f.possible)if(f.adequate(S,x)&&(added==~Mask(0)||(added&S))){
            require((x.A()&&x.r==y.c)||(!x.A()&&x.r==y.f),"more than one exceptional auxiliary");
            ++rescued;
        }
    }
};
int main(){
    auto all=spokes();
    std::map<string,Spoke> left;
    for(auto& x:all)left.emplace(x.kind,x);
    require(left.size()==6,"six initial shapes");
    for(auto& x:all) {
        const auto& r=left.at(x.kind);
        require(key(x,x)==key(r,r),"failure of initial normalization");
    }
    std::set<List> seen; Audit audit;
    for(auto& [label,x]:left)for(auto& y:all){
        if(x.f==y.f||x.V==y.V)continue;
        if(!seen.insert(key(x,y)).second)continue;
        audit.check(x,y);
    }
    std::cout<<"arms "<<all.size()<<", base scenes "<<base_scenes<<", passed "<<audit.total
        <<", mixed rich "<<audit.mixed<<", comparable "<<audit.pure<<'\n'
        <<"primary gain "<<audit.must<<" / "<<audit.adequate<<", delayed "<<audit.late
        <<", alternative private "<<audit.outer<<", exceptions "<<audit.rescued<<'\n'
        <<"extra private trials "<<expanded<<", all subsets "<<all_subsets
        <<", passing "<<surviving<<'\n';
    for(auto [k,v]:audit.histogram)std::cout<<k<<" "<<v<<'\n';
    require(all.size()==7056&&base_scenes==710,"initial counts");
    require(audit.total==132&&audit.mixed==4&&audit.pure==70,"local counts");
    require(audit.must==70&&audit.adequate==628,"common-row counts");
    require(audit.late==6&&audit.outer==120&&audit.rescued==24,"extension counts");
    require(expanded==608&&all_subsets==321024&&surviving==2772,"all family counts");
}
