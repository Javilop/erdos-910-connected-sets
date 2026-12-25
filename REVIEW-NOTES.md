# Review notes

This file collects the attacks tried on the proof of Theorem 1(i) and the answers to them. It comes from two AI review passes by Anthropic Claude, both made on 25 December 2026.

- **A paper-only review.** The reviewer read only `paper.tex` and its PDF at commit `dac3e79`, whose article text is version 1. It opened nothing else in the repository: not the verification guide, the README, `checks/` or `formal/`. It checked every step of §§2–7, and the upper bound of §8 that is needed to embed the example in ℝ³.
- **An adversarial red-team review** of version 2 (commit `0ccb1cf`). The reviewer acted as a hostile continuum theorist, dimension theorist and referee. It read all of `paper.tex`, the Formal Conjectures file for problem 910 at commit `d8c875b`, Erdős's 1944 paper, the erdosproblems database entry and the lefttosolve reductions of part (i), and it ran literature searches.

**Outcome.** Neither pass found an error.
- The paper-only review concluded that Theorem 1(i) is proved: for *k* = 1 the paper gives, in ZFC, a connected X ⊂ ℝ³ of dimension 1 such that every nondegenerate connected subset of X is homeomorphic to X. It listed eleven places where the text is compressed, each with its fill (P1–P11 in §3).
- The red-team review repelled all eight attacks. It found three small defects: two in the wording of Lemmas 5 and 6 (RT-1, RT-2), and one in how the result should be described (RT-3).
- Version 2.1 of the paper writes out P1–P11 where version 2 had not already done so, and fixes RT-1 and RT-2. The status paragraph of the README addresses RT-3.

**What this is not.** These are AI reviews, like every check of the proof so far. They are not peer review. A human topologist's reading would help most in two places: the forcing paragraph in the proof of Lemma 5 ("Forcing one exclusion by finitely many pairs"), and the two-match scheduling with one ultrafilter in Lemma 6 ("A common set of regular levels for finite lists" and "Excluding loops on the remaining points").

The labels P1–P11 and RT-1 to RT-3 are local to this file. They are unrelated to G1–G4 and D1–D33 in the verification guide. Lemma, section and equation numbers are those of the paper, which are the same in versions 1, 2 and 2.1.

## 1. Red-team review: attacks and answers

| # | Attack | Result |
| --- | --- | --- |
| 1 | Which dimension; agreement of the dimension functions without compactness; the notion used by Formal Conjectures | Repelled |
| 2 | Connected subsets that the construction might miss | Repelled |
| 3 | Hidden use of CH or of the cofinality of 𝔠; a count that is really 2^𝔠 | Repelled |
| 4 | Lemma 5 bookkeeping; a reduced word of requests fixing a point of Z, including orientation-reversing maps | Repelled; wording fix RT-1 |
| 5 | Continuity of Φ and Φ⁻¹ at Cantor points and at limits of motions | Repelled |
| 6 | Clash with known theorems | Repelled |
| 7 | Prior art: an earlier ZFC answer to part (i) | Repelled: none found |
| 8 | Other grounds for a referee to refuse | Definitions RT-2 and framing RT-3; all verification so far is by AI |

### 1.1 Which dimension?

**Attack.** "dim X = k" is ambiguous for a noncompact space. If covering dimension and the inductive dimensions disagreed, the lower bound and the embedding could use different notions. Formal Conjectures might also use another notion.

**Answer.** X is separable metrizable, being a subspace of T × W and then of ℝ^(2k+1). For such spaces the covering dimension and the small and large inductive dimensions coincide, with no compactness assumption (Engelking, *Theory of Dimensions*, Ch. 1). The upper bound in §8 is proved directly for ind, from boundaries of boxes: a nonmarker height has at most d − 1 rational coordinates, at a horizontal grid point the fixed vertical vector has no rational coordinate, and max(1, d − 1) = d − 1 = k since d ≥ 2. Heights in L ∖ M have exactly d − 1 rational coordinates, which is still at most k. The lower bound is proved for covering dimension, by the fibre argument, and the Nöbeling–Pontryagin theorem needs only dim ≤ k. So "dim X = k" is unambiguous. The Formal Conjectures statement of part (i) has no dimension hypothesis at all. Part (ii) uses the small inductive dimension, and ind X = 2 > 1 for k = 2.

### 1.2 Connected subsets that the construction might miss

**Attack.** Find a nondegenerate connected Y ⊂ X that does not satisfy the hypotheses of §§6–7. Candidates: sets meeting only finitely many Cantor levels, sets avoiding all residual points, sets with holes in the levels, one-point unions, and sets whose projection has open ends, or ends at branch sites, at gap endpoints or at residual points.

**Answer.** Since f is a function, every subset of X has the form X_S with S its projection. Lemma 3 is an equivalence for every S with at least two points: X_S is connected exactly when S is convex and the true terminals of each marker height are dense in S. A nondegenerate convex S contains a nontrivial spine interval, so it meets every Cantor level and contains residual points. No connected subset can therefore meet only finitely many levels, avoid the residual points, or have holes in the levels. Adding a point to X_S gives X_(S ∪ {x}), which the same lemma covers. The homeomorphism of §§6–7 is built for an arbitrary S satisfying Lemma 4, whatever its new ends: Lemma 2(b) covers every nonmarker target height, including heights on L, the back-and-forth of §7 enumerates all order-one points of S, and Lemma 4 gives density of both types of sites on every open arc of S. Sanity checks agree with Lemma 3: X_(T ∖ E) is disconnected, the graph over any arc is totally disconnected, and X contains no nondegenerate continuum.

### 1.3 CH, cofinality and 2^𝔠

**Attack.** Look for a hidden use of CH or of cf(𝔠) > ω, for an enumeration of length 𝔠 in which some stage needs 𝔠 fresh objects, and for a count that is really 2^𝔠.

**Answer.** The only transfinite recursion is inside Lemma 5. It runs over the at most 𝔠 compact tests (3) at each level, and at stage α < 𝔠 fewer than 𝔠 countable orbits have been used. Each open portion of a Cantor level meets 𝔠 free orbits, because their union is comeagre in a perfect Polish space, so a fresh orbit always exists, even if 𝔠 is singular. There is no recursion over the band requests of Lemma 6. Each request is a path through a countable table fixed in advance, named by the prefixes of its tag. Requests interact only through the labels on the residual set Z. Those labels are well defined because no nonempty reduced word fixes a point of Z, and they need only one choice of orbit representatives. One nonprincipal ultrafilter on ℕ is used. Everything is in ZFC. There are at most ℵ₀ · 2^ℵ₀ · ℵ₀ · ℵ₀ = 𝔠 requests (bands, type divisions, background motions, bounds), connected subsets number exactly 𝔠, and no quantity anywhere is 2^𝔠.

### 1.4 Lemma 5 bookkeeping and the loop exclusion on Z

**Attack.** Build a nonempty reduced word of band requests that fixes a residual point outside B, or a decreasing self-request whose fixed point lands in Z. Attack the step from the forest condition to Lemma 5(c). Search for a small counterexample by computer.

**Answer.** Suppose a nonempty, cyclically reduced word of band requests fixed a residual point outside B.
- *Level n.* Take a level n that is passive for every request in the word. It exists because the passive sets all belong to one ultrafilter. At level n the gaps of the trajectory form a closed walk of regular arrows. The walk has no immediate reversal, since distinct tags have distinct n-prefixes and the word is reduced. Lemma 5(c) therefore forces every arrow to be prescribed, so each point shares its n-gap with a committed site, the same site for both incident commitments because the members of A_n are separated.
- *Level m.* Let m be the first later level at which some point leaves the gap of its site. The parent gaps still carry their commitments, so their templates at level m are regular even if m is active for some request, and the walk is still non-backtracking. But now one arrow is unprescribed. This contradicts Lemma 5(c).
- *Length one and decreasing maps.* Words of length one are included, and so are decreasing self-maps of a band. An unprescribed loop is excluded in the same way, so the unique fixed point of a decreasing self-map lies in a Cantor level or is a site committed to itself. A decreasing regular self-template without prescription has its fixed point in C_n; that point cannot be old, its orbit has a reduced loop, and Lemma 5 gives it the height c_(q_n), which every motion in G_n fixes.

The step from the forest condition to (c) also holds. Prescribed regular edges lie inside F_n, and each (n−1)-gap contains at most one F-vertex. A closed non-backtracking walk with an unprescribed edge either avoids F, and then lies in the forest, or contains an excursion from F back to F of length at least 2 along forest edges; at its farthest vertex the walk must backtrack. An excursion of length 1 would be a loop.

The reviewer also ran its own brute-force search, independent of `checks/`. On random multigraphs with up to 7 vertices, prescribed edges inside F (loops allowed) and unprescribed edges kept only when they form a forest after F is contracted, it enumerated every closed walk of length at most 7 with no immediate backtracking, also at the cyclic join. Over 2415 admissible graphs there was no counterexample to Lemma 5(c). As a control, requiring a forest *without* contracting F gives a counterexample at once: two parallel edges between F-vertices, one of them prescribed. So the contraction in the paper is needed and is used correctly. That script is not part of this repository; `checks/steps/check_forest_walks.py` is the repository's own check of the same statement.

**RT-1 (wording, Lemma 5).** As written in version 2, "fresh" meant outside F and outside the vertices used so far. When the forced end is itself new, choosing the other end equal to it would be "fresh" in that sense and would create an unprescribed loop. The forest requirement forbids that loop, so there was no logical gap, but the sentence that justifies the forest should exclude it. *Fixed in version 2.1:* a fresh end is now also different from the other end, and the text notes that an edge with a fresh end never closes a cycle, a loop or a parallel pair.

### 1.5 Continuity of Φ and Φ⁻¹

**Attack.** The motion fields g_x are discontinuous in x, and limits of motions are not in G. Look for a sequence x_i → x along which (5) fails: at a Cantor point accumulated by infinitely many installation gaps, at a break, at a point of Z carrying infinitely many changes, at a band end, at an arc end matched only by a sequence, or across infinitely many shrinking components in §7.

**Answer.** Continuity never uses continuity of the motion field in x.
- *Finite retention.* For any finite family of tests only finitely many installations matter: a correction with cutoff s above all anchors leaves every such test unchanged on every input.
- *Inverses.* Such a correction commutes with the preceding motion, which fixes H_s pointwise, so the inverse fields also reduce to finite ones.
- *Cantor points and breaks.* Near a Cantor point that is not a gap endpoint the finite field is constant. At a break, an m-gap endpoint, both adjacent motions lie in G_m and fix the common height c_(q_m). Near a point of Z the finite field is constant and agrees with the background on L.
- *Ends of arcs.* At the ends of an arc the motions approach the terms of the matching sequence in the metric D, and (1)–(2) apply.
- *Infinitely many branches.* Component diameters tend to 0, attachments converge, and the nested D-balls have radii tending to 0, which gives (6).

Each step is a finite check on finitely many homeomorphisms in G.

### 1.6 Known theorems

**Attack.** Could X contradict Moise, Henderson, Cook or Hoehn–Oversteegen on hereditarily equivalent continua, Knaster and Lelek on totally disconnected sets, Kuratowski–Sierpiński on punctiform connected sets, or a Lean-proved reduction of part (i) on lefttosolve? Is there a topological invariant that separates X from some X_S?

**Answer.** X contains no nondegenerate continuum, since any connected subset is homeomorphic to X, which is not compact. So the theorems of Moise, Henderson, Cook and Hoehn–Oversteegen, which concern continua, do not apply. X is a punctiform connected graph in the tradition of Kuratowski–Sierpiński and Jones, and it is not totally disconnected, unlike the sets of Knaster and Lelek. It is consistent with every Lean-proved reduction of part (i) on lefttosolve. In particular it has the properties those reductions require of any counterexample: it is punctiform, has no relatively open σ-compact subset (by a Baire argument with (3)), and has no dispersion point. The natural invariants all transfer to every nondegenerate connected subset: the order of points (the number of components after deleting a point), the closed discrete set of branch points, the noncut points, and betweenness by cut points.

### 1.7 Prior art

**Attack.** Is there an earlier ZFC answer to part (i)? Does Erdős's question require the plane?

**Answer.** Erdős asked in 1944 (p. 445), with no restriction on the dimension, whether every connected set contains a nondegenerate connected subset not homeomorphic to it. So ℝ³ answers the question as posed, and the Formal Conjectures statement also quantifies over all dimensions. The only previously reported negative answer is Erdős's 1982 attribution to Rudin under CH. Rudin's 1958 theorem concerns countable complements and does not state the homeomorphism property; Formal Conjectures records this and keeps part (i) open in ZFC. The searches found no earlier ZFC construction, in the literature on hereditarily equivalent continua, widely connected sets, connected graphs or Erdős's connected-set problems. They covered web search, the arXiv API ("hereditarily equivalent", "widely connected", "nondegenerate connected subset" and related phrases) and GitHub code search for `erdos_910.parts.i`. MathOverflow was not searched directly, and erdosproblems.com could not be fetched by the automated reviewer. The plane case remains open.

### 1.8 Other grounds for a referee to refuse

**RT-2 (definitions, Lemma 6).** Lemma 6 used "whole gap" and "carries a commitment" without defining them, and a referee would ask for both before checking the loop exclusion. The paper-only review flagged the same point. *Fixed in version 2.1:* a whole gap at level n is an n-gap contained in the band, and the truncated gaps are the intersections of the band with the two n-gaps containing its ends. A matched pair (γ, γ′) of whole gaps carries a commitment b_j ↦ b_l if b_j ∈ γ and b_l ∈ γ′; the relation is symmetric, because the child pair containing two committed sites is prescribed at every later level, and every site in a free pair is uncommitted on its own side.

**RT-3 (framing, not the paper).** The erdosproblems database already lists problem 910 as disproved, following Erdős's 1982 report of Rudin's examples under CH. On erdosproblems this result is therefore not a transition from open to solved. It replaces an unwritten, CH-conditional answer by a written ZFC proof. The transition from open to solved concerns the Formal Conjectures statement `erdos_910.parts.i`, tagged `research open`. The status paragraph of the README now says this.

**Process.** Every check so far is by AI: the internal reviews by OpenAI Codex and the review passes by Anthropic Claude, this one included. A referee deciding whether to certify a first ZFC answer will want one human topologist to redo the forcing paragraph of Lemma 5, where the uniform neighbourhood is forced on every letter of the word and its inverse, and the loop exclusion of Lemma 6. The exposition is dense, which is a reason to ask for revisions rather than to refuse.

## 2. Paper-only review: four key doubts

### 2.1 Is there a transfinite construction over the 𝔠 requests?

There is none, and none is needed. This is the main design choice of the paper, and it is sound.
- Lemma 5 is applied once per level to a countable table that does not depend on any request. That fixes all maps and all heights on the union of the Cantor levels.
- Each of the at most 𝔠 requests then builds its match independently, by choosing at each level which table entry to use. These choices depend only on maps already realized and on the prescribed heights c_j.
- Two requests can share a formal template only when their tag prefixes agree at that level. Sharing is harmless anyway, since the template is a single fixed map.
- The only coupling between requests is through the heights on Z. Once Z carries a free action (§2.3 below), a choice of orbit representatives gives well-defined labels. ZFC suffices: no CH, Martin's axiom or diamond is used.
- The one genuine transfinite recursion is over the at most 𝔠 compact tests (3) inside Lemma 5, and it is correct for any cofinality of 𝔠.

### 2.2 Lemma 5 bookkeeping: the forest, F, freshness, exclusions

All of it is correct. The reviewer checked the following points.
1. *Prescribed edges stay inside F.* Regular prescriptions are pairs of n-gaps of members of A_n, so they lie in F_n. By the separation of A_n, each (n−1)-gap holds at most one F-vertex.
2. *The contracted unprescribed regular graph stays a forest.* Every added edge has at least one fresh end, outside F and outside every vertex used so far, and different from its other end (RT-1). So an unprescribed edge between two F-vertices, which would be a loop after contraction, is never created.
3. *(c) follows from the forest* by the excursion argument of §1.4.
4. *Exclusions are compatible with the forest.* The arrows forced near the graphs have two fresh ends, so each is an isolated edge.
5. *Rationals are preserved.* The maps modified by β need not preserve rationals, but they are temporary. Only finite rational data is committed, and the final maps are monotone completions of all of it, so they lie inside every forced tolerance.
6. *Unrestricted templates.* Their prescriptions are infinite in total, but they never enter (c). Freshness rightly ignores them, while each template still respects its own finite data.
7. *A_n and F_n in Lemma 6.* A_n increases, because separation in (n−1)-gaps implies separation in n-gaps, and A_n exhausts B by the mesh bound.

### 2.3 Does a nonempty reduced word of requests fix a point of Z?

No. The argument, written out in full with every step checked:
- Cyclically reduce the word, keeping a fixed point of Z (Z is invariant). Choose n in the intersection of the passive sets of the finitely many retained matches; these sets belong to the ultrafilter. Choose n large enough that distinct tags have distinct n-prefixes and every point x_i of the trajectory lies in a whole (n−1)-gap.
- *Level n.* Every whole gap uses a regular template, because n is passive. The n-gaps of the x_i form a closed walk in the graph of Lemma 5(c). Backtracking would need the same formal template, hence the same request, in opposite senses at consecutive letters or at the join, and cyclic reduction excludes that. So every arrow is prescribed.
- A prescribed arrow at x_i means that the outgoing request commits some d ∈ A_n in the (n−1)-gap of x_i, and the incoming request commits some d′ ∈ A_n there. Separation gives d = d′ =: d_i. Hence the d_i form a closed orbit in B, which is allowed.
- *Level m.* Since no x_i is in B, let m be the first level at which some x_i leaves the gap of d_i. Up to level m − 1 every chain carries its commitment, and committed chains that are already eligible use regular templates at every level, active or not. The walk at level m is again non-backtracking, because the prefixes are longer. But the arrow out of x_i (or into it, for an inverse letter, by bijectivity) is now unprescribed. This contradicts Lemma 5(c).
- The ultrafilter does real work. At an active level, a whole gap of x_i may belong to a freshly committed chain that is not yet eligible and still uses an unrestricted template. A common passive level rules this out simultaneously for all requests in the word. Uncommitted whole gaps always use regular templates.

### 2.4 Orientation-reversing band maps

Correct throughout. The reviewer checked every place where orientation could matter.
- *Lemma 5.* Decreasing hull maps lift by reversing split pairs. The extrema are matched in the specified orientation. β is increasing and precomposed, so the orientation of u is kept. The forced arrows are placed in the same orders, which means reversed for decreasing maps.
- *Lemma 6.* Both orientations are in the regular and the unrestricted tables. A commitment is a single child pair, so it is always compatible with the orientation. Truncated gaps keep the extremum next to the cut under reversal: under a decreasing map, a truncated gap with a minimum next to one cut goes to a truncated gap with a maximum next to the other. The motion fields and the breaks do not depend on orientation.
- *Lemma 7.* The orientation is set by the spine parameters relative to the arc order. A piece of the target arc that runs down a spine gives a decreasing band request, which is legitimate.

## 3. Steps written out (P1–P11)

The paper-only review supplied the following fills. None changes the construction or a statement.

| | Where | Step | In the paper |
| --- | --- | --- | --- |
| P1 | §2, local translations | A vector with a rational image is rational: on each cell the map is z ↦ Az + c with c rational and det A ∈ (1/2, 3/2) | v2.1 |
| P2 | Lemma 3, necessity | The middle region lies within η of [a, b], hence in O | v2.1 |
| P3 | Lemma 5, interval coordinates | The gap images are dense, and back-and-forth gives an increasing homeomorphism onto the interior rationals | v2.1 |
| P4 | Lemma 5, forcing | The neighbourhood is forced on every letter of the word, and final maps stay within tolerance | v2 |
| P5 | Lemmas 5 and 6, labels | Unique reduced transport: two reduced paths give, after free reduction, a nonempty reduced return at the starting point | v2.1 |
| P6 | Lemma 6, commitments | A symmetric definition of a pair of gaps carrying a commitment | v2.1 |
| P7 | Lemma 6, limits of motions | Distinct installed gaps never share an endpoint, so a break has two adjacent motions, both fixing its height | v2.1 |
| P8 | Lemma 6, inverse fields | ab = ba for a fixing H_s pointwise and b the identity off H_s | v2 |
| P9 | Lemma 7 | Split a sequence at the u_j and at the junctions of pieces | v2.1 |
| P10 | §7 | Distinct components have distinct attachments | v2.1 |
| P11 | §8 | The Nöbeling-type induction runs over all Euclidean spaces | v2.1 |

Version 2.1 also defines whole and truncated gaps and active and passive levels, and says why the sets A_n increase, as both reviews suggested.
