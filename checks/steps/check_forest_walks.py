"""Finite-stage simulation of Lemma 5 (Erdős #910 paper, Section 4).

At one level the paper adds arrows to countably many templates in quotient
coordinates: each template is an order-preserving (or reversing) partial
matching of the interior rationals of two hulls. Prescribed arrows of the
regular templates join gaps of a fixed finite set F. Every other arrow is
added with a fresh end: outside F, distinct from its other end, and not an end
of any arrow added before. The forcing step adds pairs whose two ends are
both fresh.

Lemma 5(c): at every stage, a nonempty closed walk of regular arrows without
immediate backtracking, also at the cyclic join, uses only prescribed arrows.

This script runs the process with the order constraints and checks (c) in
two independent ways at many stages:
  * exactly, for all lengths: the non-backtracking dart digraph has no cycle
    through an unprescribed dart (strongly connected components);
  * by brute force: depth-first enumeration of all closed non-backtracking
    walks of length at most LMAX that start with an unprescribed dart.
It also checks that every partial matching stays monotone and that a fresh
counterpart always exists in the required open order interval.

Negative control: the same process, but the counterpart is chosen among
already used vertices whenever the order interval allows it. Then closed
non-backtracking walks through unprescribed arrows appear, as they must.

Standard library only. Run: python3 -I check_forest_walks.py
"""
from fractions import Fraction
import random
import sys

DEPTH = 6                       # coarse dyadics: frequent reuse of the same gaps
SPINES = 2
LMAX = 6                        # brute-force walk length
STEPS = 500
CHECK_EVERY = 25
SEEDS = range(12)

POOL = [Fraction(k, 2 ** DEPTH) for k in range(1, 2 ** DEPTH)]


class Template:
    def __init__(self, name, dspine, rspine, sign, regular):
        self.name, self.dspine, self.rspine = name, dspine, rspine
        self.sign, self.regular = sign, regular
        self.pairs = []          # (input position, output position, prescribed?)

    def admissible(self, side, x):
        """Open interval for the partner of x (side 0: x is an input)."""
        lo, hi = Fraction(0), Fraction(1)
        for a, b, _ in self.pairs:
            u, v = (a, b) if side == 0 else (b, a)
            if u == x:
                return None      # already matched
            s = self.sign
            if (u < x) == (s > 0):
                lo = max(lo, v)
            else:
                hi = min(hi, v)
        return (lo, hi) if lo < hi else ()

    def monotone(self):
        ps = sorted(self.pairs)
        for (a1, b1, _), (a2, b2, _) in zip(ps, ps[1:]):
            if a1 == a2 or b1 == b2:
                return False
            if (b2 - b1) * self.sign <= 0:
                return False
        return True


def make_world(rng):
    F = {(0, Fraction(1, 4)), (0, Fraction(3, 4)), (1, Fraction(1, 2))}
    temps = []
    for k in range(6):
        t = Template(f"R{k}", rng.randrange(SPINES), rng.randrange(SPINES),
                     rng.choice([1, -1]), True)
        temps.append(t)
    # prescribed pairs of regular templates inside F, compatible with order
    fl = sorted(F)
    for t in temps[:4]:
        cand_in = [p for s, p in fl if s == t.dspine]
        cand_out = [p for s, p in fl if s == t.rspine]
        if cand_in and cand_out:
            t.pairs.append((rng.choice(cand_in), rng.choice(cand_out), True))
    for k in range(3):           # unrestricted templates: not in the graph
        t = Template(f"U{k}", rng.randrange(SPINES), rng.randrange(SPINES),
                     rng.choice([1, -1]), False)
        a, b = sorted(rng.sample(POOL, 2))
        c, d = sorted(rng.sample(POOL, 2))
        if t.sign > 0:
            t.pairs += [(a, c, True), (b, d, True)]
        else:
            t.pairs += [(a, d, True), (b, c, True)]
        temps.append(t)
    return F, temps


def choose(rng, spine, interval, used, F, avoid, cheat):
    """A counterpart in the open interval: fresh, or reused in the control.

    Every open interval contains infinitely many rationals, so a fresh one is
    found by refining: try coarse dyadic points of the interval first."""
    lo, hi = interval
    if cheat:
        reuse = [p for s, p in used if s == spine and lo < p < hi
                 and (spine, p) != avoid]
        if reuse:
            return rng.choice(sorted(reuse)), False
    for depth in range(1, 200):
        k = rng.randrange(1, 2 ** depth)
        p = lo + (hi - lo) * Fraction(k, 2 ** depth)
        if (spine, p) not in used and (spine, p) not in F and (spine, p) != avoid:
            return p, True
    raise RuntimeError("no fresh counterpart in the order interval")


def darts(temps):
    """Darts of regular arrows: (template, input, output, prescribed, orientation)."""
    out = []
    for t in temps:
        if not t.regular:
            continue
        for a, b, pres in t.pairs:
            e = (t.name, a)
            u, v = (t.dspine, a), (t.rspine, b)
            out.append((e, 0, u, v, pres))
            out.append((e, 1, v, u, pres))
    return out


def cyclic_unprescribed(ds):
    """Unprescribed darts lying on a cycle of the non-backtracking dart digraph."""
    n = len(ds)
    by_src = {}
    for i, (_, _, s, _, _) in enumerate(ds):
        by_src.setdefault(s, []).append(i)
    succ = [[j for j in by_src.get(ds[i][3], [])
             if not (ds[j][0] == ds[i][0] and ds[j][1] != ds[i][1])] for i in range(n)]
    index, low, onstack, stack, comp = {}, {}, set(), [], {}
    counter = [0]
    ncomp = [0]
    for root in range(n):
        if root in index:
            continue
        work = [(root, 0)]
        while work:
            v, k = work.pop()
            if k == 0:
                index[v] = low[v] = counter[0]; counter[0] += 1
                stack.append(v); onstack.add(v)
            if k < len(succ[v]):
                work.append((v, k + 1))
                w = succ[v][k]
                if w not in index:
                    work.append((w, 0))
                elif w in onstack:
                    low[v] = min(low[v], index[w])
                continue
            if low[v] == index[v]:
                while True:
                    w = stack.pop(); onstack.discard(w); comp[w] = ncomp[0]
                    if w == v:
                        break
                ncomp[0] += 1
            if work:
                parent = work[-1][0]
                low[parent] = min(low[parent], low[v])
    size = {}
    for v, c in comp.items():
        size[c] = size.get(c, 0) + 1
    bad = []
    for i in range(n):
        if ds[i][4]:
            continue
        if size[comp[i]] > 1 or i in succ[i]:
            bad.append(i)
    return bad, succ


def brute_force(ds, succ):
    found = 0
    for d0 in range(len(ds)):
        if ds[d0][4]:
            continue
        stack = [(d0, [d0])]
        while stack:
            d, path = stack.pop()
            if d0 in succ[d]:
                found += 1
            if len(path) < LMAX:
                for w in succ[d]:
                    stack.append((w, path + [w]))
    return found


def run(seed, cheat):
    rng = random.Random(seed)
    F, temps = make_world(rng)
    used = set()
    added = 0
    checks = 0
    first_violation = None
    for step in range(1, STEPS + 1):
        t = rng.choice(temps)
        if rng.random() < 0.7:
            side = rng.randrange(2)
            spine = t.dspine if side == 0 else t.rspine
            other = t.rspine if side == 0 else t.dspine
            # the given rational: often an already used vertex, sometimes in F
            olds = [p for s, p in used | F if s == spine]
            x = rng.choice(olds) if olds and rng.random() < 0.5 else rng.choice(POOL)
            iv = t.admissible(side, x)
            if not iv:
                continue
            y, _ = choose(rng, other, iv, used, F, (spine, x), cheat)
            pair = (x, y) if side == 0 else (y, x)
            t.pairs.append((pair[0], pair[1], False))
            used |= {(t.dspine, pair[0]), (t.rspine, pair[1])}
            added += 1
        else:
            for _ in range(rng.randint(2, 4)):
                x, _ = choose(rng, t.dspine, (Fraction(0), Fraction(1)), used, F,
                              None, False)
                iv = t.admissible(0, x)
                if not iv:
                    continue
                y, _ = choose(rng, t.rspine, iv, used | {(t.dspine, x)}, F,
                              (t.dspine, x), cheat)
                t.pairs.append((x, y, False))
                used |= {(t.dspine, x), (t.rspine, y)}
                added += 1
        if not all(tt.monotone() for tt in temps):
            raise AssertionError(f"seed {seed}: matching not monotone at step {step}")
        if step % CHECK_EVERY == 0:
            ds = darts(temps)
            bad, succ = cyclic_unprescribed(ds)
            bf = brute_force(ds, succ)
            checks += 1
            if (not bad) != (bf == 0) and bf > 0:
                raise AssertionError("SCC and brute force disagree")
            if bad and first_violation is None:
                first_violation = (step, len(bad), bf)
            if not cheat and (bad or bf):
                raise AssertionError(f"seed {seed}: Lemma 5(c) fails at step {step}")
    return added, checks, first_violation


def main():
    total_added = total_checks = 0
    for seed in SEEDS:
        a, c, v = run(seed, cheat=False)
        total_added += a; total_checks += c
        assert v is None
    print(f"fresh rule: {len(SEEDS)} runs, {total_added} arrows added, "
          f"{total_checks} stage checks; no closed non-backtracking walk uses an "
          f"unprescribed arrow (exact SCC test and brute force up to length {LMAX}).")
    hits = 0
    for seed in SEEDS:
        _, _, v = run(seed, cheat=True)
        if v is not None:
            hits += 1
            if hits == 1:
                print(f"negative control, seed {seed}: first violation at step {v[0]}, "
                      f"{v[1]} unprescribed darts on cycles, {v[2]} short closed walks.")
    print(f"negative control (reuse instead of fresh): violations in {hits} of "
          f"{len(SEEDS)} runs.")
    if hits == 0:
        sys.exit("negative control found nothing: the test would be vacuous")


if __name__ == "__main__":
    main()
