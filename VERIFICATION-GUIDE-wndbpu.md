# Verification guide for Sections 4–7 (EPAD submission wndbpu)

This guide is for a referee checking the part of the paper that the
[EPAD review of wndbpu](https://erdosproblemaday.com/submission/wndbpu) left unchecked: Sections 4–7.
These are Lemma 5 (simultaneous maps on the Cantor levels), Lemma 6 (band matching), Lemma 7
(arc matching) and the assembly over the whole tree. Together they give the homeomorphism
X → X_S for every nondegenerate connected subset, which is all of part (i). The review checked
Sections 2, 3 and 8.

**Except for explicit links to v2.2, line numbers refer to version 1 of the paper,** [`paper.tex` at the reviewed commit `4ab7513`](https://github.com/Javilop/erdos-910-connected-sets/blob/4ab751369a36fa6c62d61f78da441f6c0cd9c188/paper.tex),
which was unchanged through commit `7428748`. Version 2 of `paper.tex` folds G1–G4 (§5) into the proof and adds
references. It keeps all theorem, lemma, section and equation numbers, but its line numbers differ. This guide adds:

- a reading order and ten key claims, K1–K10, with line ranges (§0);
- line-by-line derivations of every step the text states briefly, D1–D33, and the Lemma 5 schedule in full, B1–B8 (§§1–4);
- four points of exposition, G1–G4, written out in full (§5);
- two Lean 4 libraries in `formal/`, 63 theorems with no `sorry` and only the standard axioms: the finite, order-theoretic and algebraic steps, and conditional forms of several written steps (§7). These are abstract lemmas, and several are one-line facts. None mentions W, T or the Cantor levels, and none states Theorem 1 or the Formal Conjectures statements: the construction and the theorem are not formalized;
- two numerical scripts in `checks/steps/`, each with a negative control (§8).

## Summary

- **Correction, 26 December 2026.** The first version of this guide missed an installation condition in Lemma 6.
  The EPAD reviewer of wndbpu identified the gap and suggested delaying installation. D15, G1 and G2(b) below
  now describe the [corrected v2.2 rule](paper.tex#L807-L861).
- **Four points of exposition deserve a full write-up** (§5): a gap with two roles when bands overlap (G1);
  words of length one, including orientation-reversing self-requests (G2); the commutation behind the
  inverse fields (G3); and forcing the Lemma 5 exclusion on every letter of the word (G4). These clarifications left the original statements intact. Version 2.2 later
  changed the installation rule in Lemma 6. See D15 below.
- **Eleven further points are terse but correct** (§6). The most useful two:
  - "fresh" in Lemma 5 must also exclude the other end of the same arrow;
  - in Lemma 6 the inverse-retention identity is needed for a whole tail of high changes, not just one.
- **The finite-stage implication used for (c) has two separate Lean proofs.** Both derive it from the
  freshness rule alone, for finite multigraphs and walks of any length, with no appeal to the forest picture
  (`closed_walk_prescribed`, `closed_walk_uses_only_prescribed`). They do not prove Lemma 5(c) for the
  construction itself; that application is the written argument.
  The level-m separation step that Lemma 6 uses to exclude loops on Z is checked too (`separated_unprescribed`).
- **The proof is in ZFC.** Choice is used for one nonprincipal ultrafilter (l.733), for well-orderings
  of length 𝔠 (l.601–606) and for orbit representatives (l.801). CH is not used. A singular 𝔠 is handled
  explicitly (l.605–606).

## 0. Reading order and key claims

**Toolkit, from the checked sections.** Read these first:
- the comparison (5) and the matching notion (4) at l.189–209;
- Lemma 2 at l.211–222;
- the graph test (3) at l.304–319;
- the statements of Lemmas 3 and 4 at l.321–324 and l.373–379.

**Key claims.**

| | Lines | Claim |
|---|---|---|
| K1 | 189–209 | D-closeness of motions lets one swap g_n y_n for h_n y_n in every convergence test. Matching (4) survives any reindexing that tends to ∞, monotone or not. |
| K2 | 466–489 | Non-prescribed arrows of *regular* templates, each with one fresh end, give Lemma 5(c). |
| K3 | 490–578 | Each reduced return from K_r to K_r is excluded by finitely many fresh rational arrows. Hence no reduced word sends an old point to an old point, and fixed sets are nowhere dense. |
| K4 | 580–608 | The orbit classification gives consistent labels. The recursion of length 𝔠 gives (3). |
| K5 | 644–764 | Commitments and installations. At passive levels every whole gap uses a regular template. One ultrafilter selects a match per request, and finitely many retained matches share an unbounded set of passive levels. |
| K6 | 766–807 | A reduced loop on Z gives a closed walk at a common passive level n, whose arrows are all prescribed by (c). At the first separation level m one arrow is unprescribed, contradicting (c). |
| K7 | 691–730, 809–855 | Clearance and increasing cutoffs make the motion fields stabilize. Finite initial segments agree on any finite set of tests, for the fields and for their inverses, which gives (6) and (7). |
| K8 | 860–977 | The threshold N(h,δ). Bands with backgrounds K_j and λ_j → 0 give sup D(g_x,h) ≤ r′+λ < δ. (7) holds up to the ends. |
| K9 | 1006–1064 | Nested balls satisfy (i)–(iii). Back-and-forth over terminals exhausts T and S. |
| K10 | 1066–1112 | Horizontal continuity, then vertical continuity at accumulation points via (11). |

**How the claims chain together.**
1. K2 and K3 give K4, which is Lemma 5.
2. Lemma 5(c) and K5 give K6.
3. K5, K6 and K7 give Lemma 6.
4. K1 underlies K7, K8 and K10.
5. Lemma 6 and the threshold give K8, which is Lemma 7.
6. Lemma 7 and K9 give the bijection Φ : T → S, and K10 makes it a graph homeomorphism.
7. With the reduction at l.982–983 and Lemmas 3–4, this is Theorem 1(i).

## 1. Lemma 5 (l.420–609)

**D1 (interval coordinates, l.439–464).** ρ is the distribution function of a nonatomic measure with full
support on C, followed by an increasing homeomorphism of [0,1] that carries the countable dense set of gap
images onto ℚ ∩ (0,1). In these coordinates:
- an internal gap of a portion is an interior rational of the quotient hull;
- every point of the portion that is not a gap endpoint is an interior irrational;
- a template is a monotone homeomorphism of closed quotient hulls that matches interior rationals bijectively. It lifts uniquely, sending the split pair at a rational to the split pair at its image, in reversed order if the map decreases;
- ρ(P) misses every interior rational (no endpoint of an n-gap lies in C_{n−1}, l.268), so it is compact and nowhere dense.

**D2 (which graph, l.466–477).** The graph in (c), and in the forest condition, consists of the arrows of
*regular* templates only. Unrestricted templates carry arbitrary finite prescriptions (l.655–657) and never
enter it. That is what "Initial prescriptions of unrestricted templates do not enter" (l.476) means.

**D3 (freshness).** Every arrow added to a regular template after its prescribed pairs has an end that, at the moment it is added:
- lies outside F;
- is not an end of any earlier added arrow;
- **differs from the other end of the same arrow.**

The third condition matters when a regular template maps a gap to itself, since otherwise the new arrow would be a loop. Loops are forbidden anyway (l.472). Admissible choices always exist: the order constraints from a finite monotone partial matching leave a nonempty open interval, and an open interval contains infinitely many rationals (l.478). In the forcing step take both ends fresh **and distinct** (l.562–563). This is always possible, since each slot contains infinitely many rationals, and it implies the three conditions.

**D4 (proof of (c)).** The paper contracts F and argues in a forest (l.483–489). A direct argument also works,
and this is the one proved in Lean (`closed_walk_prescribed`). Suppose a closed walk without immediate
backtracking uses an unprescribed arrow, and let t be the latest one added among those used. Its fresh end c_t
lies outside F, so no prescribed arrow ends at c_t. No earlier added arrow ends there either, by freshness,
and no later one is used, by the choice of t. Finally c_t ≠ p_t (D3), so t is not a loop. Hence the step of the
walk next to t at c_t must use t again, in the opposite sense: an immediate backtracking. The cyclic join is covered by indexing the walk by ℤ/(n+1).
`freshness_needed` shows the rule cannot be dropped: two unprescribed arrows between the same two vertices
already give a non-backtracking closed walk.

**D5 (the tests suffice, l.490–514).** A return x_0, …, x_s either has pairwise distinct positions before the
last, or its shortest prefix ending at a repeated position is a return of the second kind ("x_s = x_j")
with distinct earlier positions. This is `first_repeat`. The positions are interior irrationals: x_0 ∈ K_r
avoids interior rationals, and templates preserve the irrationals. So finitely many distinct points admit
disjoint compact intervals with rational ends, inside the open hulls. K_r is compact in each spine, which is
all that is used, because each Q_i and the output lie in single spines.

**D6 (compact prefix sets, l.517–525).** Fix the temporary completions u_0, …, u_{s−1}, which are homeomorphisms
of closed hulls. The allowed prefixes form the set {x : x_0 ∈ K_r ∩ Q_0, x_i ∈ Q_i, x_{i+1} = u_i(x_i)}, a closed
subset of a compact product. Its projection Z_i at position i is u_{i−1}(Z_{i−1}) ∩ Q_i. By induction:
- Z_i is compact;
- Z_i is nowhere dense, as a homeomorphic image of a nowhere dense set;
- Z_i avoids rationals, because a completion maps interior irrationals to interior irrationals.

**D7 (the β-modification, l.527–543).** Cut Q_{s−1} at its rational ends and at the frozen inputs of the
oriented letter u that lie in it. Z_* = Z_{s−1} avoids rationals, so each piece of Z_* lies at positive
distance from the cuts. u^{−1}(A) is closed and nowhere dense, so each cell contains an open interval missing
it. Move the convex hull of the piece of Z_* in that cell into such an interval, by an increasing piecewise
linear map fixing the cell ends; a singleton is simply sent to a point of the interval. The result β is
increasing, is supported in Q_{s−1}, fixes the ends of Q_{s−1} and every frozen input, and satisfies
β(Z_*) ∩ u^{−1}(A) = ∅.

**D8 (prefixes unchanged, l.545–552).** Replace u by uβ and u^{−1} by β^{−1}u^{−1}. Take a prefix x_0, …, x_{s−1}.
- A use of u at position i < s−1 has input x_i ∈ Q_i, and Q_i is disjoint from Q_{s−1}. So β x_i = x_i.
- A use of u^{−1} at position i < s−1 has output x_{i+1} ∈ Q_{i+1}. If i+1 < s−1, then Q_{i+1} is disjoint from Q_{s−1}, so β^{−1} does nothing to the output. If i+1 = s−1, the word would contain u^{−1}u, which reduction excludes.

So the old and new equations x_{i+1} = (letter)(x_i) are equivalent, in both directions. The set A is unchanged:
it is either K_r, or Z_j for some j < s, and Z_j depends only on the prefix equations. A new forbidden trajectory
would therefore have x_{s−1} ∈ Z_* and β x_{s−1} ∈ u^{−1}(A), which is impossible.

**D9 (a uniform neighbourhood, l.554–558).** Suppose maps v^k converge to the modified maps uniformly on the
closed hulls, together with their inverses, and each v^k has a forbidden trajectory x^k. Pass to a convergent
subsequence. The limit trajectory satisfies x_0 ∈ K_r and x_i ∈ Q_i, since both sets are closed. It satisfies
x_{i+1} = u_i(x_i), by uniform convergence and continuity of the limit maps. Finally x_s ∈ K_r, or x_s = x_j,
since both conditions are closed. So the modified maps would have a forbidden trajectory, contradicting D8.

**D10 (forcing it by finitely many pairs, l.559–568).** Let τ be the radius given by D9. Add forced pairs on
*every* template occurring in the word (G4), near the graph of its modified map and in the order of the frozen
pairs. After the perturbation to fresh rationals, consecutive inputs and consecutive outputs stay below τ/2
(l.564–565), and each forced pair is within ε of the graph, with ε as small as we like. `mesh_uniform` shows
that every monotone completion through these pairs is within τ/2 + ε < τ of the map, uniformly on the hull. The inverse is handled the
same way with the roles of the coordinates exchanged, and a decreasing map by composing with x ↦ −x.
Both vertices of each forced pair are fresh, so D3 and D4 still apply.

**D11 (conclusions, l.570–578).** Every cycle is finite, so it would have appeared at a finite stage.
That gives (c) for the final matchings. A reduced word sending an old point to an old point is a return from
K_r to K_r, since ρ(P) ⊆ K_r, and these are excluded. Suppose a reduced word fixed a nonempty open part of its
domain. Some p_i is dense there, and p_i ∈ K_r for r ≥ i, so a lift of p_i would be such a return. Hence the
fixed set, which is relatively closed in an open domain, is nowhere dense.

**D12 (labels, l.580–608).**
1. Two old points in one orbit would give an old-to-old return, which is excluded. Two reduced paths from the old point to the same point give a nonempty reduced return after free cancellation; cancelling uu^{−1} only deletes a back-and-forth on the same point, because the maps are injective. So transport is unique, and the old labels extend consistently.
2. The images of nowhere dense sets are nowhere dense, because each word is a homeomorphism between relatively open subsets of C. Since there are countably many words, the old orbits form a meagre F_σ.
3. Gap endpoints form an invariant set. It is disjoint from C_{n−1} (l.268) and hence from the old orbits. The value c_{q_n} is fixed by every h_u ∈ G_n, so this labelling respects (a) and gives (b).
4. Orbits that have a reduced loop lie in ⋃_{v,w} v(Fix w), a countable union of nowhere dense closed-in-open sets.
5. The free part of every portion is therefore comeagre in a perfect Polish space. It contains a Cantor set, so 𝔠 points and hence 𝔠 countable orbits.
6. Treat the ≤ 𝔠 compact tests in order type the initial ordinal of 𝔠. Every proper initial segment has size < 𝔠, so a free orbit not yet used meets the interior of each projection, away from 0 and 1. Its point x gets a height w with (x, w) ∈ K, and w ∉ M.
7. Transport by motions of G keeps heights outside M, because G preserves M.
8. Later levels label only new points, so (3) for C_n is never disturbed.

### The Lemma 5 construction as one countable schedule (l.466–578)

The text interleaves matching tasks, the forest rule and the exclusion tasks in one back-and-forth.
Here is the schedule at a fixed level, with its invariants.

**B1 (data at stage k).** For each of the countably many templates τ there is a finite partial matching P_τ^k of
interior rationals of its two quotient hulls, increasing or decreasing as specified. P_τ^0 consists of the
prescribed pairs of τ. Vertices are gaps, that is, interior rationals together with their spine. "Added"
arrows are those put in after stage 0.

**B2 (tasks).** Enumerate in one ω-sequence the tasks of two kinds:
- (M) a triple (τ, side, q), with q an interior rational on that side of τ: make sure q is matched;
- (X) an exclusion test of D5: r, a nonempty reduced word w, disjoint rational-ended intervals Q_0, …, Q_{s−1}, and the end condition (x_s ∈ K_r, or x_s = x_j for a given j < s).

Both families are countable. Stage k+1 handles task k.

**B3 (an (M) task).** If q is already matched in P_τ, do nothing. Otherwise the finitely many pairs of P_τ
confine the partner of q to a nonempty open interval J: between the partners of the nearest matched neighbours
of q, in the reversed order if τ decreases, or up to a hull end if q has no neighbour on that side. No matched
point of the other side lies in J, so every candidate is unmatched. J contains infinitely many rationals. Finitely many are excluded: F, the ends of all added arrows, and q itself. Choose a
remaining q′ and add the pair joining q and q′. Its fresh end is q′, as D3 requires.

**B4 (an (X) task).** Carry out D6–D10. The temporary completions pass through every pair of every P_τ^k, as
the text requires ("retaining all finite data", l.518). Each forced pair lies in a nonempty open order slot
between neighbouring retained pairs, and the slot contains no matched point in either coordinate. So both of
its ends can be moved within that slot to fresh rationals, keeping the order of the forced pairs.
Only these finitely many forced pairs are kept, and the completions are discarded.

**B5 (invariants).** Each step preserves three things:
- (I1) every P_τ is a finite monotone matching containing the prescribed pairs of τ;
- (I2) every pair added to a regular template had, when added, an end as in D3;
- (I3) nothing is ever removed.

By D4, (I2) gives (c) at every finite stage. A closed walk in the final graph is finite, so it already lies
in some finite stage. Hence (c) holds for the union.

**B6 (the limit).** Every interior rational on each side of each τ has its (M) task, so P_τ^ω is a monotone
bijection between the two dense sets of interior rationals. Order completion extends it uniquely to a
homeomorphism of the closed hulls, which lifts to C by D1.

**B7 (exclusions persist).** Take an (X) task handled at stage k, with τ_X the radius given by D9. By (I3), the final map of
each template in the word is a monotone map through all the pairs forced at stage k. By `mesh_uniform` (D10),
the final map and its inverse are within τ_X of the modified maps, so by D9 they avoid the test. Later stages
never undo this. Later temporary completions also pass through these pairs, so they are automatically within
the earlier tolerances, and nothing has to be coordinated between tasks.

**B8 (the frozen pairs).** The modified maps pass through every retained pair. β fixes each frozen input a of
u, so uβ(a) = u(a). On the other side, β^{−1}u^{−1}(u(a)) = β^{−1}(a) = a. The mesh of D10 can therefore be
placed between consecutive retained pairs, in their order.

## 2. Lemma 6 (l.623–856)

**D13 (A_n and the table, l.645–663).** A_n is the longest initial segment {b_1, …, b_k}, with k ≤ n, whose
members lie in distinct (n−1)-gaps.
- It is nondecreasing in n, because points in distinct (n−1)-gaps lie in distinct n-gaps.
- It exhausts B: gap names include the spine, and the mesh is at most 3^{−n}, so any finitely many residual points are eventually separated.
- |F_n| ≤ n. The table is countable: countably many portions and finite prescriptions, G_n countable, 2^n prefixes.

**D14 (extremal conventions, l.666–689).**
- At level N the band ends are residual, so C_N ∩ band is compact with both extrema.
- A whole open gap meets C_{n+1} in a portion with no extrema, because the new Cantor set accumulates on both gap ends (l.268–269).
- A truncated gap has exactly one extremum, next to the band cut.

So the conventions match, and every interior residual point eventually lies in a whole matched gap.

**D15 (cutoffs and clearance, l.692–730, corrected in [v2.2](paper.tex#L807-L861)).** The original reading of l.706–711
did not rule out a target center remaining in the source region, where it could later need an image. Apply the following
rule within each match, including both end preparations.

1. For $b_j\mapsto b_l$ choose $U$ strictly above both height coordinates, upper bounds for the inherited and new
   motions $a,a'$, all earlier cutoffs and bounds on the chain, and the specified $R$ if any.
2. Keep the horizontal commitment and the inherited motion during the wait. Require $a,a'\in G_m$ and
   $b_i\in A_m$ whenever $i+\sqrt2\le U+2$. Both lists are increasing and exhaustive. There are finitely many
   indices to include, so this costs finitely many levels within preparation or the active turn. The passive
   match simply advances with its previously eligible commitments.
3. In the ambient source $m$-gap the only such site is $b_j$. In the ambient target gap it is $b_l$. This follows
   from separation already at level $m-1$ and is tested **before** cutting an end gap down to its band.
   For $j\ne l$ a later use of either center in its opposite role is outside the corresponding installed pair.
   For $j=l$ both roles are already occupied. A paired end is outside the interior list on its own side.
4. Every descendant pair stays within the installed pair on both sides. The next centers therefore both have
   height coordinates above $U+2$, giving $s=\min(j',l')+\sqrt2-\theta>U+1$ for $0<\theta<1$.

This gives all three estimates used in the limit argument.

- c_{j′} and c_{l′} lie in H_s, as Lemma 2(a) needs;
- s exceeds an upper bound of the inherited motion, so the new motion is b·a with b supported in H_s and a fixing H_s pointwise;
- since U is also chosen above all earlier cutoffs on the chain, **cutoffs strictly increase along each chain**.

Sites are used once on each side, so min(j′, l′) → ∞ along a chain, and the cutoffs tend to ∞.

If R is specified, every site height satisfies j + √2 > R, so θ can be chosen with s ≥ R, and every change is a
postcomposition supported in H_R. Without R, the unrestricted rule is needed only over the initial background
and only when min(j, l) + √2 ≤ R_h for a fixed upper bound R_h of h, which happens finitely often.

**D16 (the passive-level invariant, l.735–753).** This is not stated as one sentence, but it is what l.784–795
use. At a level passive for a match:
- all its commitments are eligible, with both sites in A_n (l.745–747);
- every installation is complete;
- the end preparations are finished (l.719, l.735).

Hence every whole gap uses a regular template: committed chains are regular "always thereafter" (l.685–686),
and uncommitted whole gaps use regular templates with no prescription (l.688–689).

**D17 (ultrafilter, l.733, l.754–764).** The passive sets of the two provisional matches are disjoint and cover
a cofinite tail, so exactly one of them lies in U (`uf_select`). For finitely many retained matches, the
intersection of their passive sets lies in U, and a nonprincipal ultrafilter contains no bounded set, so the
intersection is unbounded (`uf_common`). U is used only to select. Both provisional matches handle every task,
so the retained one is total. Order completion extends it, because the gaps shrink and closed child gaps lie
strictly inside their parents.

**D18 (loops on Z, level n, l.772–789).**
1. Make the word cyclically reduced by conjugation. It stays nonempty, because a reduced word of the form r r^{−1} does not exist.
2. Choose n passive for every request in the word, large enough that distinct tags have distinct length-n prefixes and every visited point lies in a whole (n−1)-gap of each incident match.
3. The n-gaps of the points form a closed walk of regular arrows.
4. An immediate reversal would be the same template in opposite senses. That means the same prefix, hence the same tag and the same request, so the word would contain r r^{−1}.
5. By (c), every arrow is prescribed. Each visited point therefore lies in the n-gap of a committed site, and the two incident commitments name sites of A_n in the same (n−1)-gap. Members of A_n lie in distinct (n−1)-gaps, so the two sites coincide: this is the **designated site**.
   The roles of the gaps do not matter here (G1).
6. Words of length one are included (G2).

**D19 (level m, l.790–799).** Z excludes B, so no point equals its designated site. Let m be the first level
at which some point x_k lies in a different m-gap from its designated site. At level m−1 every visited point
shares its (m−1)-gap with its designated site, and those gaps carry their commitments, so the templates at
level m are regular with a single prescribed pair: the m-gaps of the committed sites. The walk at level m has
no immediate reversal, as in D18. At x_k, the outgoing and incoming arrows each have their x_k-side end
different from the prescribed end on that side, so both are unprescribed. This holds for forward and backward
steps alike (`separated_unprescribed`, using `step_designated`). That contradicts (c).

**D20 (labels on Z, l.801–807).** No nonempty reduced return exists, so transport by the h|L is well defined on
each orbit. Every change agreed with its predecessor on L (Lemma 2(a)), so g_x|L = h|L, and (6) holds on Z.
A consequence worth noting as a sanity check: two distinct requests never agree at a point of Z.

**D21 (stabilization, l.810–826).** Along a chain, a_{k+1} = b_k a_k, with b_k supported in H_{s_k},
a_k fixing H_{s_k} pointwise, and s_k increasing. Then a_n and a_n^{−1} agree with a_k and a_k^{−1} off H_{s_k},
for every n ≥ k (`chain_stable`). Given A, take the first k with s_k > A: all later motions agree on {v ≤ A}.
These regions exhaust W by their interiors, so the limits are mutually inverse homeomorphisms. A point of a
level, or a site, lies in only finitely many installed regions.

**D22 (finite fields, l.827–833).** A test d_i with v(a_i) < s − 1 equals 1 on H_s, so it is unchanged by any
motion supported in H_s (`test_unchanged`). Along a chain, once s_k > max_{i≤t} v(a_i) + 1, the first t tests of
a_n y and of a_n^{−1} y no longer depend on n (`chain_tests`). Only finitely many changes have cutoff below any
bound. Read "finite initial segment" literally: keep the first K installations **in construction order**.
Installations are sequential (l.718–719), so the outer value at every break is the true parent motion.

**D23 (property (7), l.835–855).**
1. Enlarge the segment by x's own data. Then the finite field equals the true g_x at x.
2. At each break the two adjacent values fix the break height c_{q_m}, so both carry f(x) to f(φx). Each is a homeomorphism.
3. If y_i → f(x), the finite field sends y_i to f(φx). Its first t tests agree with the true field, so every test of g_{x_i}y_i converges to its value at f(φx). By (5), g_{x_i}y_i → f(φx).
4. **Converse.** One step of the inverse is (ba)^{−1} = a^{−1}b^{−1} = b^{−1}a^{−1} (`commute_fix_supp`, `inv_high_change`). The argument needs this for the whole high tail. Let a be the motion in force just before the first change that the finite segment omits, and s the cutoff of that change, so that a fixes H_s pointwise. Let B be the product of that change and all later ones. Every later change is supported in H_{s_k} ⊆ H_s, because the cutoffs increase, so B is supported in H_s. Then g_x = Ba and g_x^{−1} = B^{−1}a^{−1}. B^{−1} is supported in H_s (`inv_supp`), so it leaves the first t tests unchanged. `chain_tests` packages this induction.
5. At a band end, the finite field equals the end motion on a one-sided neighbourhood: only finitely many corrections are retained, and each later one lies in a strictly smaller gap away from the end.

## 3. Threshold and Lemma 7 (l.860–977)

**D24 (threshold, l.861–871).** If g = bh with b supported in H_R, R > 1 + max_{i≤t} v(a_i) and 2^{−t} < δ/4,
then the first t tests of g and h agree on every input (`test_unchanged`). The tail is ≤ 2^{−t} (`tail_le`),
so D(g, h) < δ/4. The threshold depends only on R, so it is uniform over a family with a common upper bound.
For the exception, D ≤ 1 < 8/4.

**D25 (bounds, l.911–957).** Put r′ = max(r, δ/4) and λ = (δ − r′)/3. Then λ > 0 and r′ + λ < δ (`arc_constants`).
- A noncentral band j has motions within λ_j/4 < λ of K_j, and D(K_j, h) ≤ r ≤ r′, so D(g, h) < r′ + λ (`band_bound`).
- The central band and the division motions are within δ/4 ≤ r′ of h. Each u_j has the bound of its outward band.
- The supremum is therefore at most r′ + λ/4 < δ, which is (a), strictly.

**D26 (choosing the u_j, l.926–937).** Each prohibition excludes finitely many sites. Choose u_0, u_{−1}, …
toward the left end, each excluding the sites prohibited for the next band; symmetrically for u_1, u_2, … toward
the right end. The u_j are auxiliary sites, never branch sites, so they are never trivalent, and they have the
"other" type on both sides.

**D27 (ends, l.959–970).** If x_i → e_−, the bands j_i → −∞, not necessarily monotonically. D(g_{x_i}, H_{e_−,|j_i|})
≤ λ_{j_i}/4 → 0, so by (5) one may replace g_{x_i} y_i by H_{e_−,|j_i|} y_i. Then (4) applies along the indices
|j_i| → ∞, monotone or not (l.205–209). Approach through the u_j themselves uses the outward-band choice
(l.950–953). Taking y_i = f(x_i) gives continuity of the graph map in both directions.

**D28 ((b), l.972–977).** Approximate all but finitely many bands by their backgrounds; these have a common
upper bound, since there are finitely many pieces and each endpoint sequence has one. Use Lemma 6's finite fields
on the rest, plus the finitely many division motions.

## 4. Assembly (l.980–1112)

**D29 (balls (i)–(iii), l.1006–1032).**
- **Margin.** By Lemma 7(a), μ = δ − sup_x D(g_x, h) > 0.
- **Nesting.** If D(h_i, g_{p_i}) < η/2 and 3η/2 < μ, then g_{p_i} ∈ B(h_i, η) ⊆ B(h, δ) (`ball_nest`).
- **(ii).** The thresholds N(h_i, η) are bounded, since the h_i have a common upper bound, and the least indices m_i → ∞. So (ii) holds for all but finitely many i.
- **Fallback.** The parent ball satisfies (i), and (ii) holds there by the parent's own (ii); for the initial region, N(id, 8) = 0.
- **(iii).** At index i, use the finest of the first i choices that works. Each η_k works from some index I_k on, so only finitely many radii exceed η_k.

**D30 (extension, l.1035–1054).**
- The terminal sequences are within max(D(g_p, h), δ/4) < δ of h.
- In the second option, Lemma 2(b) with ε = δ/4 gives a sequence within δ/4 of h that matches m to w, with a common upper bound.
- The required true terminals exist by Lemma 4.
- Nesting keeps every later motion in the pair's ball.

**D31 (exhaustion, l.1056–1064).** A terminal of index K that is never used lies in nested components where, at
every generation, a terminal of smaller index is prescribed. These terminals are all distinct, because a used
terminal becomes an arc end and leaves every later component. That would give infinitely many distinct indices
below K (`no_infinite_earlier`). Every point lies between two terminals, by Lemma 4, and the unions are convex.
So Φ is a bijection.

**D32 (continuity, l.1066–1085).**
- **Diameters.** If infinitely many components had points at distance ≥ ε from the arc, those points would be pairwise ≥ 2ε apart, because their paths pass through distinct attachments. That contradicts total boundedness.
- **One unused direction.** At an interior trivalent point there is exactly one unused direction (l.994–995). So the case "one fixed component attached at x" passes to the child arc, where no unused component attaches at x.
- **Inverse.** Continuity of Φ^{−1} uses the mirror-image argument on the S side.

**D33 (display (11), l.1086–1106).** The motion at x_i and g_{p_i} lie in a common ball of radius δ_i, so they are
within 2δ_i (`common_ball`). A single test is at most 2^j times D (`single_test`, which uses 0-based indexing).
Hence the bound 2^{j+1}δ_i. At a terminal realized by a sequence, apply this term by term and pass to the limit:
the terms send z_i to z_i′ by (4), and d_j is continuous. Finally, (5), (11) and (7) on the fixed arc give
the two equivalences displayed at l.1100–1104.

**The last paragraph (l.1107–1112).** Lemma 6 is applied once, to the list of all ≤ 𝔠 requests, before
any target is chosen. The types induced by an arbitrary pruning S are among them, so every nondegenerate
connected subset is covered.

## 5. Four points of exposition, written out (folded into version 2 of the paper)

**G1. A gap with two roles (l.679–689, l.740–747).** The source and target bands of one request may overlap or
coincide. This is common, since S ⊆ T shares spines with T. A gap γ can then be a source gap paired with φ(γ)
and also a target gap paired with φ^{−1}(γ).
- **Convention.** A commitment belongs to an ordered gap *pair*. Each provisional match keeps a source list and a target list.
- **Templates.** γ in its source role is refined by the template on (γ, φγ), and in its target role by the template on (φ^{−1}γ, γ). Distinct ordered pairs use separate templates. If γ is paired with itself, the two descriptions give one ordered pair and one template, with at most one prescribed child pair. The source and target lists remain separate. See [v2.2](paper.tex#L774-L790).
- **Reading the text.** "Neither gap already carries a commitment" (l.680) and "no second commitment … while it carries one" (l.683) refer to the role in question.
- **Freedom after finitely many levels.** Refining a site until its gap is free (l.742–745) uses only the list of its own role. That list is finite at every turn, so the mesh argument still applies. The partner of a free gap is free, because commitments are recorded on pairs.
- **The loop exclusion is unaffected.** At a visited point the two incident commitments may come from different roles, but both name sites of A_n in the same (n−1)-gap, so the sites are equal (D18.5).

The README states the convention under "A gap can have two roles". In v2.2 the installation condition in D15 also applies when a site occurs on both lists.

**G2. Words of length one (l.766–799).**
- **(a) A loop.** Suppose a single request r and a point x ∈ Z satisfy φ_r(x) = x.
  1. At a common passive level n, the n-gap γ of x is matched to itself by a regular template. This is a closed walk of length one. It has no immediate reversal, since a reversal needs two consecutive steps on the same arrow in opposite senses.
  2. By (c) the arrow is prescribed. So γ is the n-gap of both sites of a commitment b_j ↦ b_l. Both lie in A_n and in one (n−1)-gap, so j = l: a self-commitment b ↦ b. This is allowed when b has the requested type on both sides.
  3. Z excludes B, so x ≠ b. Let m be the first level at which x and b lie in different m-gaps. The template on the (m−1)-gap is regular and prescribes only the pair (m-gap of b ↦ m-gap of b).
  4. The m-gap of x is mapped to itself by an unprescribed arrow. This unprescribed loop is excluded by (c). In Lean, freshness gives c t ≠ p t, so an unprescribed arrow is never a loop, and both `closed_walk_prescribed` and `separated_unprescribed` allow walks of length one.
- **(b) Orientation-reversing self-requests.** If the two bands of a request are the same band with reversed orientation, φ is a decreasing self-homeomorphism with exactly one fixed point x*. By (a), x* ∉ Z, so x* is a point of some C_n or a site of B.
  - This agrees with the mechanism. On a self-paired whole gap refined by a regular template, a fixed internal gap would be a loop arrow. By (c) it must be prescribed, so it is the child gap of a self-commitment; otherwise the fixed point of that template lies in C_n.
  - **Installation in v2.2.** A self-paired parent may acquire a commitment with $j\ne l$. Its single template
    keeps the two designated child gaps paired as the match refines. Wait until the sites are in distinct ambient
    gaps before installing the motion (D15). At separation, a fixed residual point cannot remain in either of
    these gaps, which are paired to distinct partners. For $j=l$ the common site is occupied in both roles.
    In both cases the loop argument above still uses the first separation of the residual point from its site.
    The same clearance condition is imposed before truncation for a pair of band ends.

Version 1 does not treat this case separately. Version 2 adds (a) and the conclusion of (b) after the loop exclusion of Lemma 6.

**G3. The commutation behind the inverse fields (l.849–852).** Let a fix H_s pointwise, and let b be the identity off H_s.
- If y ∈ H_s, then by ∈ H_s: b is a bijection fixing the complement pointwise, so it maps H_s onto H_s. Hence a(by) = by = b(ay).
- If y ∉ H_s, then ay ∉ H_s: a is a bijection fixing H_s pointwise, so it maps the complement onto itself. Hence b(ay) = ay = a(by).

So ab = ba, and (ba)^{−1} = a^{−1}b^{−1} = b^{−1}a^{−1} (`commute_fix_supp`, `inv_high_change`). D23.4 applies this to the whole high tail.

**G4. The Lemma 5 exclusion must be forced on every letter (l.554–568).** After the β-modification, the tuple
of maps consists of uβ and β^{−1}u^{−1} together with the *temporary* completions of all the other letters.
Those completions are discarded; the final maps of the other templates are fixed only at later stages. So the
uniform neighbourhood must be forced on **every** template occurring in the word, as well as on u. The word may
use either orientation of a template, so the neighbourhood must also control inverses. One mesh does both.
Consecutive inputs and consecutive outputs stay below τ/2, so `mesh_uniform` bounds the map, and with the
coordinates exchanged it bounds the inverse. This is how "near their graphs" (l.557) should be read. B7 then
gives persistence.

## 6. Terse but correct points (no change of statement)

| # | Lines | Point | Completion |
|---|---|---|---|
| 1 | 466–477 | "The remaining undirected multigraph" | Non-prescribed arrows of regular templates only; "fresh" also excludes the other end of the same arrow (D2, D3). |
| 2 | 495–500, 554–568 | K_r and the uniform neighbourhood | K_r is compact in each spine, which suffices; forced pairs go on every template in the word (D5, D9, D10). |
| 3 | 585–599 | Meagre sets and Cantor sets | Words are homeomorphisms between relatively open sets, and the excluded set is a meagre F_σ (D12). |
| 4 | 735–753 | Passive-level invariant | Stated in D16. |
| 5 | 706–730, 809–822 | Monotone cutoffs are load-bearing | D15, D21. |
| 6 | 849–855 | Inverse retention | The identity is needed for the whole tail, and it holds (D23.4). |
| 7 | 827–844 | "Finite initial segment" | Means the first K installations in construction order (D22). |
| 8 | 835–848, 959–967 | (7) at band ends and piece ends | D23.5, D27. |
| 9 | 1056–1085 | Tree-level continuity | One unused direction; the mirror argument on S (D31, D32). |
| 10 | 902–916 | Spine-change pieces in Lemma 7 | Their division motions are within δ/4 ≤ r′ of h, which is why r′ = max(r, δ/4) and not r (D25). |
| 11 | 1028–1032 | The fallback ball in §7 | It inherits (ii) from the parent region (D29). |

## 7. Lean: `formal/`

Two libraries, 63 theorems in all. Both were compiled with `lean -DwarningAsError=true` against a prebuilt
Mathlib tree at commit `fc4f59e` (Lean 4.36.0). `formal/Axioms.lean` prints the axioms of every theorem: each
depends only on a subset of `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`,
`native_decide` or `ofReduceBool`. GitHub Actions repeats the build with `lake build` on every push and runs
`formal/ci/check.sh`: the axiom reports, the keyword scan and a kernel replay of each proof module.

**`FiniteSteps.lean`** (27 theorems): unconditional statements about finite walks, permutations, real
sequences, metric balls, ultrafilters and monotone maps.

| Theorem | Used at |
|---|---|
| `closed_walk_prescribed`, `freshness_needed` | Lemma 5(c), D4, B5, G2 |
| `first_repeat` | the tests suffice, D5 |
| `mesh_cell`, `mesh_find`, `mesh_uniform` | forced pairs, D10, B7, G4 |
| `step_designated`, `separated_unprescribed` | level m in the loop exclusion, D19, G2 |
| `uf_select`, `uf_common` | ultrafilter selection, D17 |
| `maps_compl`, `maps_supp`, `inv_supp`, `commute_fix_supp`, `inv_high_change` | high changes and inverses, D15, D23, G3 |
| `test_unchanged`, `chain_stable`, `chain_tests` | stabilization and retention of tests, D21–D23 |
| `partial_tail`, `tail_le`, `metric_summable`, `single_test` | threshold and display (11), D24, D33 |
| `arc_constants`, `band_bound` | Lemma 7(a), D25 |
| `ball_nest`, `common_ball` | balls (i) and display (11), D29, D33 |
| `no_infinite_earlier` | exhaustion of terminals, D31 |

**`Erdos910/`** (36 theorems in seven modules). Each theorem proves one step from hypotheses that quote what
the paper says the step uses; the module docstrings quote the sentences. A conditional theorem shows that the
step follows from those facts. Their truth for the concrete W and T is the paper's claim.

| Module and main theorems | Paper |
|---|---|
| `Forest`: `closed_walk_uses_only_prescribed` | Lemma 5(c), a second proof from the freshness invariant, with arbitrary parallel edges (D4) |
| `Transport`: `reduced_transport_unique`, `reduced_paths_to_old_unique`, `labels_respect_letters`, `transport_step`, `exists_cycReduced` | labels in Lemma 5 and on Z in Lemma 6 (D12.1, D20); cyclic reduction (D18.1) |
| `Tests`: `tendsto_iff_of_tests`, `D_triangle`, `eq_of_D_eq_zero`, `tendsto_iff_of_D_tendsto_zero`, `Matches.comp`, `Matches.of_D_close`, `finaltest` | comparison (1) and D a metric (K1); matching under any reindexing (K1, D27); (5) up to the ends of an arc (D27); bound (11) (D33) |
| `Bookkeeping`: `segLen_mono_and_exhausts`, `retained_mem`, `exists_common_level`, `tendsto_min_least_indices` | A_n (D13); ultrafilter selection (D17); least indices m_i → ∞ in (ii) (D29) |
| `Connectivity`: `connectivity_iff`, `necessity`, `sufficiency` | Lemma 3, from explicit hypotheses on markers, paths and the graph test (checked by EPAD) |
| `Counting`: `card_connected_subsets_eq_continuum`, `eq_graph_of_subset_graph`; `Dimension`: `gdelta_contains_fibre`, `fibre_cover_of_low_multiplicity` | the count 𝔠 and the fibre lemma of the dimension lower bound in §8 (checked by EPAD); a subset of the graph is determined by its projection (l.982) |

**What is not formalized.** The topology of W and T, the Cantor-level coordinates, the transfinite labelling,
the limits of motions, covering dimension and the assembly are written arguments. Lean covers the finite and
algebraic steps that these arguments call on, and checks that several written steps follow from the facts they cite.

## 8. Numerical checks: `checks/steps/`

Both scripts use only the Python standard library (3.10 or later). The first takes about 15 seconds, the second about 6 minutes.

| Script | What it shows |
|---|---|
| `check_forest_walks.py` | Runs the arrow process of Lemma 5 with order constraints, prescribed pairs in F, unrestricted templates, single matching tasks and forcing pairs, as in B2–B4. It checks (c) at 213 stages in two independent ways: exactly, by strongly connected components of the non-backtracking dart graph, and by brute-force enumeration of closed walks up to length 6. Twelve runs add 8,924 arrows, and no violation occurs. **Negative control:** reusing old vertices instead of fresh ones produces violations in all 12 runs. |
| `check_beta_exclusion.py` | Works in exact rational arithmetic on 40 instances that genuinely contain a forbidden trajectory (a K-type test). It draws 52 such instances and skips 12 by its own filters: in some, the interval model of the nowhere dense set covers a whole cell or touches a rational cut, which cannot happen for the paper's K, since K is nowhere dense and avoids the rationals; in the others, no tolerance down to 1/6400 can be certified. For each it constructs β as in D7 and checks that β fixes the ends of Q_{s−1} and every frozen input, that the allowed prefix sets are **exactly** unchanged, and that the modified maps avoid the test. It repeats the β step for 40 repeat-type tests. It then certifies a tolerance as in D9 (the τ-thickened prefix sets miss K; tolerances from 1/200 to 1/6400 occur), forces pairs on a mesh of a third of it as in D10, and draws random monotone completions. All of them avoid the test, and their distance to the modified maps and their inverses is at most 0.32 of the tolerance, as `mesh_uniform` predicts. **Negative controls:** through a coarse mesh (1/6), 11 of 120 completions meet the test again; with pins only where the modified map equals the original, the original completion meets it in 40 of 40 instances. |

These are consistency checks on finite models. The proof is the written argument.

## 9. Limits

- **Version 2 of the paper folds in the points of §5** and changes no statement or construction. The points in §§5–6 are completions, not corrections.
- **Not machine-checked:** the topological and transfinite parts listed at the end of §7.
- **No independent human peer review** of this guide is claimed.

---

Prepared on 25 December 2026 with assistance from Anthropic's Claude. D15, G1 and G2(b) corrected on 26 December with assistance from OpenAI Codex.
