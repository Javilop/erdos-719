// Copyright (c) 2026 Javi Lopez. MIT, see ../LICENSE.
#include "patterns.hpp"
#include "requests.hpp"
void controls() {
    k=4;
    require(checked(rows("0123 0156 0124 0145 0125 0136"),2),
            "rejected a valid two-step example");
    require(!checked(rows("0123 0156 0124 0145 0136 0126"),2),
            "missed a failure after two steps");
    require(!checked(rows("0123 0156 0124 0145"),2),
            "missed a failure after one step");
    require(!checked(rows("0123 0156 2457"),2),
            "missed an augmentation");
    require(!checked(rows("0123 0156 0124"),2),
            "missed an initial empty position");
    bool caught=false;
    try {
        patterns::count(patterns::table.at(7).form,rows("0236"),{});
    } catch (const std::logic_error& e) {
        caught=std::string(e.what())=="missing forced row";
    }
    require(caught,"accepted an incorrect strengthening of Mixed III");
    std::cout << "One positive and five negative controls passed\n";
}
int main() {
    try {
        controls();
        tests=0;
        patterns::run();
        requests::run();
        std::cout << "Two implementations agreed on " << tests << " local tests\n";
    } catch (const std::exception& e) {
        std::cerr << "Check failed: " << e.what() << '\n';
        return 1;
    }
}
