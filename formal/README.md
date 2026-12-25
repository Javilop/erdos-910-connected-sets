# Lean lemmas for the finite and conditional steps

This folder holds two Lean libraries. Neither builds the concrete spaces W and T, the Cantor levels or the construction itself. Each theorem proves one step of the written argument, either outright or from hypotheses that quote what the paper says the step uses. A conditional theorem is only as strong as its hypotheses; their truth for the concrete spaces is the paper's claim. [The verification guide](../VERIFICATION-GUIDE-wndbpu.md) maps each theorem to its use.

**`FiniteSteps.lean`** (27 theorems) covers the finite, order-theoretic and algebraic steps of Sections 4–7:

- Lemma 5(c) from the freshness rule, for closed walks of any length, and an example showing that the rule cannot be dropped;
- the separation step at the first separating level in the proof of Lemma 6;
- the algebra of high changes: commutation, inverses, stabilization of chains, and retention of tests for the fields and their inverses;
- the tail and single-test bounds for the test metric;
- the metric bookkeeping of Lemma 7 and of the nested balls in Section 7;
- the first-repeat reduction, selection by one nonprincipal ultrafilter, exhaustion of terminals, and the monotone mesh bound used to force an exclusion.

**`Erdos910/`** (36 theorems in seven modules) covers:

- Lemma 3 in both directions, from explicit hypotheses on markers, paths and the graph test (`Connectivity`);
- the count of 𝔠 connected subsets and the fibre lemma of the dimension lower bound in Section 8 (`Counting`, `Dimension`);
- unique reduced transport, equivariance of the transported labels and cyclic reduction (`Transport`);
- a second, separate proof of the finite-stage implication behind Lemma 5(c), from the freshness invariant (`Forest`);
- the comparison (1), the metric D, matching under arbitrary reindexing, (5) up to the ends of an arc and the bound (11) (`Tests`);
- the sets A_n, ultrafilter selection and the least indices of disjoint components (`Bookkeeping`).

The topology, the transfinite labelling, the limits of motions, covering dimension and the assembly itself are not formalized.

The pinned versions are Lean 4.36.0 and Mathlib `v4.36.0` (commit `fc4f59e`).

```bash
lake exe cache get
lake build
bash ci/check.sh
```

[GitHub Actions](https://github.com/Javilop/erdos-910-connected-sets/actions) runs these commands on every push to `main`, with the official Lean 4.36.0 release whose checksum is pinned in [ci/install-lean.sh](ci/install-lean.sh). The lakefile compiles with `-DwarningAsError=true`, so any warning fails the build. [ci/check.sh](ci/check.sh) then runs [ci/axioms.py](ci/axioms.py). It rejects `sorry`, `axiom` and similar keywords in the sources, elaborates `Axioms.lean` and requires all 63 reports to use at most `propext`, `Classical.choice` and `Quot.sound`, with no other output. Finally `leanchecker` replays the declarations of each of the eight proof modules in the Lean kernel. Mathlib is imported in full and comes from its cache, so its own declarations are not replayed. The workflow keeps the logs as artifacts.
