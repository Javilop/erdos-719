#include "../checks/requests.hpp"
#include <fstream>
int main() {
    std::vector<Record> designated;
    std::ofstream out("chosen.in");
    for (int m:{3,4}) for (int s=2;s<m;++s) requests::generate(m,s,designated);
    for (auto& R:designated) {
        out<<R.given[0]<<' '<<R.M.size();
        for(size_t i=0;i<R.M.size();i++) {
            out<<' '<<R.M[i]<<' '<<R.L[i].size();
            for(auto q:R.L[i]) out<<' '<<q;
        }
        out<<'\n';
    }
}
