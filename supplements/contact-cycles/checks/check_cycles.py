"""Compare both complete generation methods and test each labelled form."""
from collections import Counter
from pathlib import Path
from circuits import canonical, check_cycle, cycles, need, points
from intervals import mask_sets


def check(write=False):
    lines = ["length\tpoint_masks\tone_each\ttwo_each\tunused\tloop_lengths\tcase"]
    for n, labelled, types in ((4, 1, 1), (6, 17, 6), (8, 889, 85)):
        generated = {points(c): c for c in cycles(n)}
        other = list(mask_sets(n))
        need(set(generated) == set(other), "generations disagree")
        need(len(generated) == len(other) == labelled, "labelled count")
        reps = {}
        for masks, c in generated.items():
            value = check_cycle(c)
            key = canonical(masks, n)
            need(reps.setdefault(key, value) == value, "symmetry issue")
        need(len(reps) == types, "dihedral count")
        for masks, (singles, internal, spare, sizes, case) in sorted(reps.items()):
            fields = (n, ",".join(map(str, masks)), singles, internal, spare,
                      ",".join(map(str, sizes)) or "-", case)
            lines.append("\t".join(map(str, fields)))
        print("Cycle length", n, "labelled", len(generated), "types", len(reps))
        if n == 6:
            cases = Counter(value[-1] for value in reps.values())
            need(cases == {"A": 3, "B": 1, "C": 1, "-": 1}, "six-cycle types")
            print("Six-cycle types in A, B, C and without loops",
                  *(cases[k] for k in "ABC-"))
    path = Path(__file__).with_name("cycles.tsv")
    record = "\n".join(lines)+"\n"
    if write:
        path.write_text(record)
    need(path.read_text() == record, "cycle table differs")


if __name__ == "__main__":
    check()
