#pragma once
#include "blocks.hpp"

void controls() {
    // At a long book with three tips, one single position obstructing
    // both of the other indicated positions would violate positivity.
    // The points t,b,c,d,e,f,g are renamed 0,1,2,3,4,5,6.
    Rows M=rows("0123 0345 2346");
    Lists L{rows("0124 0125"),rows("0145 0245 0456"),rows("2456")};
    check(!possible(M,L),"forbidden neighbor at a long book");
    check(possible({M[1],M[2]},{L[1],L[2]}),"long-book pair alone");
    std::cout<<"Long book obstruction: absent on the pair, present on the triple\n";

    // Dropping one required row can destroy positivity.
    Rows cycle=rows("0123 0156 0124 0145 0136");
    check(residuals(cycle,2,true),"five-cycle test");
    cycle.pop_back();
    check(!residuals(cycle,2,false),"missing completion");
    // A ten-row example with an empty position first at distance three.
    Rows sample=rows("0123 0346 0267 0124 0125 0146 0257 0136 0237 0236");
    check(residuals(sample,3,false),"radius two");
    Rows witness=rows("0124 0136 0257");
    check(packing(witness),"distance-three packing");
    for(Row x:witness)
        check(std::count(sample.begin()+3,sample.end(),x),"distance three");
    for(Row x:sample)
        check(x==witness[0]||touch(x,witness[1])||touch(x,witness[2]),"empty position");
    // Positive does not imply exactly one replacement.
    Rows book=rows("0123 0124 0125 6789 678A");
    check(residuals(book,2,false)&&!residuals(book,2,true),"different list sizes");
    // The two definitions of touching, including equality, are important
    // for the local privacy and payment checks.
    check(!valid(rows("0123 0156"),rows("0124 0123")),"non-private option");
    check(!packing(rows("0123 0123")),"duplicate row");
    // Removing one purchase in the equality example leaves a row unpaid.
    Rows F;
    for(const Type& t:types)if(t.name=="mixed")
        check((F=exact_mixed(t)).size()==14,"mixed negative test");
    bool missed=false;
    for(Row x:F)
        if(!blocks::covered(x,{row("034"),row("015"),row("024"),row("023")}))missed=true;
    check(missed,"missing purchase");
    std::cout<<"Negative controls passed\n";
}
