"""Controls for the maximum-product assumption and malformed inputs."""
from examples import score
from cover import construct, initial, menus, need
from upgrades import row, move


def rejected(f, why):
    try:
        f()
    except ValueError as err:
        need(str(err) == why, "wrong validation error")
        return
    raise ValueError("control accepted")


def unmaximized_pairs():
    # The two-colour obstruction of the earlier private-square article.
    t = row(0, 1, 2, 3)
    u = [move(t, i, 4+i) for i in range(3)]
    singles, family = set(u), set(u) | {t}
    for i in range(3):
        for c in range(2):
            w = row(3, 4+i, *[7 + 2*j + c for j in range(3) if j != i])
            singles.add(w)
            family.add(w)
            for j in range(3):
                if j != i:
                    family.add(move(u[i], j, 7 + 2*(3-i-j) + c))
    need(score(family) == (9, 2), "wrong negative optimum")
    all_menus, _ = menus(family, singles, [])
    paid = set.union(*(initial(v, all_menus[v])[1] for v in singles))
    need({z for z in family if not any(f <= z for f in paid)} == {t},
         "wrong missed member")
    rejected(lambda: construct(family, singles, []), "wrong residual owners")
    print("Maximum packing alone", len(singles), "singles miss one three-owner target,",
          "optimum product (9, 2)")


def malformed():
    u, v, w = row(0, 1, 2, 3), row(0, 1, 2, 4), row(0, 1, 5, 6)
    family = {u, v, w}
    rejected(lambda: construct({row(0)}, set(), []), "expected four-sets")
    rejected(lambda: construct({u}, {w}, []), "invalid singles")
    rejected(lambda: construct(family, {v}, [(u, w)]), "invalid pair")
    rejected(lambda: construct(family, {v}, [(u, v)]), "repeated position")
    rejected(lambda: construct(family, {u, v, w}, []), "single contact")
    rejected(lambda: construct(family, {u, w}, []), "extra private or ownerless member")
    print("Six invalid products rejected")


if __name__ == "__main__":
    unmaximized_pairs()
    malformed()
