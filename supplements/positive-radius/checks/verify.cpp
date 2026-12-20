#include "tables.hpp"
#include "choices.hpp"
#include "restore.hpp"
#include "cross.hpp"
#include "blocks.hpp"
#include "controls.hpp"
int main() {
    try {
        verify_tables();
        choices::run();
        demands::run();
        cross::run();
        restore::run();
        blocks::run();
        controls();
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
