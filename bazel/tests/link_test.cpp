#include <iostream>
#include <z3++.h>
#include <z3_version.h>

int main() {
    unsigned major, minor, build, revision;
    Z3_get_version(&major, &minor, &build, &revision);
    if (major != Z3_MAJOR_VERSION || minor != Z3_MINOR_VERSION ||
        build != Z3_BUILD_NUMBER || revision != Z3_REVISION_NUMBER) {
        std::cerr << "Header version " << Z3_FULL_VERSION
                  << " differs from library version " << Z3_get_full_version() << '\n';
        return 1;
    }

    try {
        // These lookups fail if a static link drops z3_registrations.cpp.
        z3::context ctx;
        z3::probe size(ctx, "size");
        z3::simplifier simplify(ctx, "simplify");
        auto solver = z3::tactic(ctx, "smt").mk_solver();
        auto x = ctx.int_const("x");
        solver.add(x > 0);
        solver.add(x < 0);
        auto result = solver.check();
        if (result != z3::unsat) {
            std::cerr << "Expected unsat, got " << result << '\n';
            return 1;
        }
    }
    catch (z3::exception const& error) {
        std::cerr << error << '\n';
        return 1;
    }
}
