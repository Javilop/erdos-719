#include "patterns.hpp"
#include "requests.hpp"

int main() {
    patterns::run();
    std::cout << "Direct cross-checks " << tests << '\n';
    requests::run();
    // In this overlap, testing only the single targets would be insufficient.
    // The full check fails, and trying further private rows does not rescue it.
    Record A{rows("1234 0235 0136 2478 1467"),
        {rows("2346"),rows("0357"),rows("0346 0367"),
         rows("0478"),rows("3467 0467")},rows("0123 1247")};
    require(A.proper() && !requests::selection(A,A.given[0])
            && !requests::selection(A,A.given[1]),"control data");
    require(gains(A,A.singles()) && !gains(A,~Mask{0})
            && !requests::finish(A),"weak versus full control");
    std::cout << "Control: weak test alone admits the conflicting overlap\n";
}
