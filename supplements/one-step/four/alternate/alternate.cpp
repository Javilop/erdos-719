// Independent cross-check of one-step contact gains and simultaneous
// observed lists, using subfamilies of shared rows for augmentation.
// Input chosen.in exported from requests::generate. listcheck.py separately
// enumerates the orbits of unmarked requests by unrestricted point labels.
#include <iostream>
#include <fstream>
#include <vector>
#include <cstdint>
#include <bit>
#include <array>
#include <cassert>
#include <algorithm>
#include <set>
#include <map>

using namespace std;
using Row=uint32_t;
using List=vector<Row>;
Row unit(int i){assert(0<=i&&i<32);return Row(1)<<i;}
int card(Row v){return popcount(v);}
bool hits(Row a,Row b){return card(a&b)>2;}
bool free_from(Row a,const List& b){for(Row x:b)if(hits(a,x))return false;return true;}
List labels(Row a){List p;for(int x=0;x<32;++x)if(a&unit(x))p.push_back(unit(x));return p;}
List choices(Row u,Row space){
    List v;
    for(Row x:labels(u))for(Row y:labels(space&~u))v.push_back((u^x)|y);
    return v;
}
struct Tile{Row u;List p;};
struct Scene{
    vector<Tile> cells;
    List claim;
    int n()const{return (int)cells.size();}
    Row support()const{
        Row s=0;
        for(auto& c:cells){s|=c.u;for(Row y:c.p)s|=y;}
        for(Row t:claim)s|=t;
        return s;
    }
    Row where(Row t,int moved=-1,Row to=0)const{
        Row v=0;
        for(int i=0;i<n();++i)if(hits(t,moved==i?to:cells[i].u))v|=unit(i);
        return v;
    }
    bool fits(Row U,Row q,int i)const{
        if(q==U||where(q)!=unit(i))return false;
        for(Row p:cells[i].p)if(!hits(q,p)||p==q)return false;
        return true;
    }
    bool valid()const{
        for(auto& c:cells){
            Row owners=where(c.u);
            if(card(owners)>1)return false;
            for(Row p:c.p){
                if(where(p)!=owners)return false;
                for(Row q:c.p)if(!hits(p,q))return false;
            }
        }
        return true;
    }
    bool succeeds(Row T)const{
        List fixed; vector<List> rich;
        for(auto& c:cells)if(hits(c.u,T)){
            if(c.p.size()==1){assert(!hits(c.p[0],T));fixed.push_back(c.p[0]);}
            else rich.push_back(c.p);
        }
        for(auto& v:rich)erase_if(v,[&](Row q){return hits(q,T)||!free_from(q,fixed);});
        if(rich.empty())return true;
        if(rich.size()==1)return !rich[0].empty();
        assert(rich.size()==2);
        for(Row p:rich[0])for(Row q:rich[1])if(!hits(p,q))return true;
        return false;
    }
    // A larger packing is the union of a nonempty stable collection S
    // of shared rows, a partial choice of privates at positions hit by S,
    // and all unaffected representatives. Conversely every larger packing
    // can be put in this form by filling untouched positions with U_i.
    bool rises(const List& extra)const{
        List pack;
        auto fill=[&](auto&& recur,Row left,int need)->bool{
            if(need<=0)return true;
            if(need>card(left))return false;
            int k=countr_zero(left);
            left^=unit(k);
            for(Row p:cells[k].p)if(free_from(p,pack)){
                pack.push_back(p);
                bool ok=recur(recur,left,need-1);
                pack.pop_back();
                if(ok)return true;
            }
            return recur(recur,left,need);
        };
        auto choose=[&](auto&& recur,size_t first,Row touched)->bool{
            if(touched&&fill(fill,touched,1+card(touched)-(int)pack.size()))return true;
            for(size_t j=first;j<extra.size();++j)if(free_from(extra[j],pack)){
                pack.push_back(extra[j]);
                bool ok=recur(recur,j+1,touched|where(extra[j]));
                pack.pop_back();
                if(ok)return true;
            }
            return false;
        };
        return choose(choose,0,0);
    }
    // For every required move i -> P, check by direct before-and-after
    // owner masks if position j retains a private row. If it does not,
    // enumerate actual possible extra rows by changes at U_j.
    bool realizes(bool full,Row forbid_extra=0)const{
        bool link[7][7]{},tested[7][7]{};
        assert(n()<=7);
        for(int i=0;i<n();i++)for(int j=0;j<n();j++)if(i!=j)
            for(Row p:cells[i].p)if(!free_from(p,cells[j].p))link[i][j]=true;
        for(int i=0;i<n();i++)for(int j=0;j<n();j++)if(i!=j)
            for(int k=0;k<n();k++)if(k!=i&&k!=j){
                if(min({cells[i].p.size(),cells[j].p.size(),cells[k].p.size()})>1)continue;
                if(link[i][j]+link[j][k]+link[k][i]>=2)tested[i][j]=true;
            }
        vector<List> needs;
        List extra=claim;
        for(int i=0;i<n();i++)for(Row p:cells[i].p)for(int j=0;j<n();j++){
            if(!tested[i][j])continue;
            if(!full&&cells[j].p.size()>1&&!(forbid_extra&unit(j)))continue;
            bool found=false;
            for(Row q:cells[j].p)if(where(q,i,p)==unit(j))found=true;
            for(Row q:extra)if(where(q,i,p)==unit(j))found=true;
            if(found)continue;
            List options;
            for(Row q:choices(cells[j].u,cells[i].u))
                if(where(q)==(unit(i)|unit(j))&&where(q,i,p)==unit(j))
                    options.push_back(q);
            if(options.empty())return false;
            if(options.size()==1) extra.push_back(options[0]);
            else needs.push_back(options);
        }
        auto visit=[&](auto&& recur,size_t j)->bool{
            if(j==needs.size())return !rises(extra);
            for(Row q:needs[j]){
                extra.push_back(q);
                bool ok=recur(recur,j+1);
                extra.pop_back();
                if(ok)return true;
            }
            return false;
        };
        return visit(visit,0);
    }
    void dump(ostream& o)const{
        o<<n()<<' '<<claim.size();
        for(Row t:claim)o<<' '<<t;
        for(auto& c:cells){o<<' '<<c.u<<' '<<c.p.size();for(Row q:c.p)o<<' '<<q;}
        o<<'\n';
    }
};
uint64_t matched=0,merged=0,weak=0,tried=0,kept=0,strong=0;
uint64_t wrong_neighbors=0,all_neighbors=0;
int longest=0;
void complete(Scene& C,int depth=0){
    longest=max(longest,depth);
    if(C.realizes(true)){strong++;C.dump(cerr);return;}
    Row space=C.support(); space|=unit(bit_width(space));
    for(int i=0;i<C.n();i++)if(C.cells[i].p.size()==2){
        Tile& b=C.cells[i];
        bool touched=false;
        for(int j=0;j<C.n();j++)if(i!=j)for(Row q:C.cells[j].p)
            if(hits(q,b.p[0])&&hits(q,b.p[1]))touched=true;
        if(!touched)continue;
        for(Row p:choices(b.u,space))if(C.fits(b.u,p,i)){
            tried++;
            b.p.push_back(p);
            if(!C.succeeds(C.claim[0])&&!C.succeeds(C.claim[1])&&C.realizes(false)){
                kept++;complete(C,depth+1);
            }
            b.p.pop_back();
        }
    }
}
void neighbors(const Scene& A){
    // Start from every possible new representative, then list each
    // common neighbor of V and the marked private. This differs from
    // the two coupled substitutions used in the original checker.
    Row U=A.cells[0].u,P=A.cells[0].p[0],T=A.claim[0];
    Row n=bit_width(A.support())+2;
    Row space=unit(n)-1; assert((U&~T)&P);
    auto range=[&](auto&& recur,Row left,Row V,int need)->void{
        if(need>0){
            while(card(left)>=need){
                int j=countr_zero(left);
                left^=unit(j);
                recur(recur,left,V|unit(j),need-1);
            }
            return;
        }
        if(card(V&U)!=2||hits(T,V)||A.where(V))return;
        for(auto& c:A.cells)if(!free_from(V,c.p))return;
        for(Row q:choices(V,P))if(hits(q,P)){
            Scene C=A;
            C.cells.push_back({V,{q}});
            if(!C.valid())continue;
            ++all_neighbors;
            Row common=0;
            for(Row r:choices(U,V))if(hits(V,r)&&!hits(r,P)&&!hits(r,q)){
                assert(!common);common=r;
            }
            assert(common);
            if((U&~T)==(U&~common))continue;
            ++wrong_neighbors;
            assert(!C.realizes(false));
        }
    };
    range(range,space,0,4);
}
using Diagram=array<Row,32>;
map<pair<int,int>,vector<Diagram>> cache;
const vector<Diagram>& bijections(int p,int q){
    // For t identified external labels choose a t-subset of either
    // alphabet and a bijection. The rest are disjoint by definition.
    auto name=pair{p,q};
    if(cache.contains(name))return cache[name];
    auto& out=cache[name];
    for(Row L=0;L<unit(p);++L)for(Row R=0;R<unit(q);++R)if(card(L)==card(R)){
        List src=labels(L);
        do{
            Diagram d{};
            int a=0,b=p;
            for(int x=0;x<q;x++)d[x]=(R&unit(x))?countr_zero(src.at(a++)):b++;
            out.push_back(d);
        }while(next_permutation(src.begin(),src.end()));
    }
    return out;
}
ofstream survivors("survive.in");
void joint(const Scene& A,const Scene& B){
    Row U=A.cells[0].u,P=A.cells[0].p[0],V=B.cells[0].u,Q=B.cells[0].p[0];
    Diagram im{};
    im[countr_zero(V&~Q)]=U&~P;
    im[countr_zero(Q&~V)]=P&~U;
    auto image=[&](Row z)->Row{
        Row v=0;while(z){v|=im[countr_zero(z)];z&=z-1;}
        return v;
    };
    List f=labels(U&P),g=labels(V&Q);
    List a=labels(A.support()&~(U|P)),b=labels(B.support()&~(V|Q));
    int p=a.size(),q=b.size();
    for(int t=0;t<q;t++)a.push_back(unit(bit_width(A.support())+t));
    auto& ids=bijections(p,q);
    do{
        for(int t=0;t<3;t++)im[countr_zero(g.at(t))]=f.at(t);
        if(image(V&~B.claim[0])==(U&~A.claim[0]))continue;
        for(auto& d:ids){
            matched++;
            for(int t=0;t<q;t++)im[countr_zero(b[t])]=a[d[t]];
            Row W=image(B.claim[0]);
            bool wrong=false;
            int attach[4]{};
            for(int j=1;j<B.n()&&!wrong;j++){
                Row v=image(B.cells[j].u);
                Row mask=A.where(v);
                if(!mask){attach[j]=-1;continue;}
                int i=countr_zero(mask);
                if(v!=A.cells[i].u){wrong=true;break;}
                if((A.cells[i].p.size()==1)!=(B.cells[j].p.size()==1)){wrong=true;break;}
                if(A.cells[i].p.size()==1&&image(B.cells[j].p[0])!=A.cells[i].p[0]){wrong=true;break;}
                attach[j]=i;
            }
            if(wrong)continue;
            Scene C=A; C.claim.push_back(W);
            for(int j=1;j<B.n();j++){
                if(attach[j]==-1){
                    attach[j]=C.n();
                    C.cells.push_back({image(B.cells[j].u),{}});
                }
                List& options=C.cells[attach[j]].p;
                for(Row u:B.cells[j].p){
                    Row y=image(u);
                    if(find(options.begin(),options.end(),y)==options.end())options.push_back(y);
                }
            }
            if(card(C.where(C.claim[0]))!=A.n()||card(C.where(W))!=B.n()||!C.valid())continue;
            merged++;
            if(C.succeeds(C.claim[0])||C.succeeds(C.claim[1]))continue;
            if(!C.realizes(false))continue;
            weak++;
            C.dump(survivors);
            complete(C);
        }
    }while(next_permutation(f.begin(),f.end()));
}
int main(){
    vector<Scene> all;
    ifstream input("chosen.in");
    int n;Row T;
    while(input>>T>>n){
        Scene R;R.claim={T};
        for(int i=0;i<n;i++){
            int t;Row u;input>>u>>t;List b(t);
            for(Row& x:b)input>>x;
            R.cells.push_back({u,b});
        }
        assert(R.valid()&&R.realizes(false)&&!R.succeeds(T));
        neighbors(R); all.push_back(R);
    }
    cout<<"records "<<all.size()<<", viable neighbors "<<all_neighbors
        <<", differing "<<wrong_neighbors<<endl;
    for(size_t i=0;i<all.size();i++)for(size_t j=0;j<=i;j++)joint(all[j],all[i]);
    cout<<"Raw "<<matched<<" proper "<<merged<<" preliminary "<<weak
        <<" expansions "<<tried<<" retained "<<kept<<" depth "<<longest
        <<" actual "<<strong<<endl;
    assert(matched==18256728&&merged==4847666&&weak==35862&&tried==147461&&kept==1784&&!strong);
}
