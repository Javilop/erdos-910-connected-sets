# Connected Euclidean sets with a single nondegenerate connected type

**Javi Lopez · December 2026 · v2.2, 26 December 2026**

[Paper v2.2 (PDF, CI artifact)](https://github.com/Javilop/erdos-910-connected-sets/actions/workflows/check.yml?query=branch%3Amain) · [LaTeX source](paper.tex) · [Paper v1 (PDF)](https://github.com/Javilop/erdos-910-connected-sets/blob/7428748599f71b72e815c056b4127bff12015196/paper.pdf) · [Review notes](REVIEW-NOTES.md) · [Public checks](https://github.com/Javilop/erdos-910-connected-sets/actions) · [Erdős #910](https://www.erdosproblems.com/910)

For each positive integer *k*, the paper constructs in ZFC a connected subset of Euclidean space of dimension *2k* + 1. The set itself has dimension *k*. Every connected subset with at least two points is homeomorphic to the entire set, and there are exactly continuum many such subsets.

Taking *k* = 2 gives a single example in five-dimensional space for both questions. The first property already holds for the example with *k* = 1 in three-dimensional space. There is no claim of a planar example.

**Status.**
* The [erdosproblems.com](https://www.erdosproblems.com/910) database lists Problem 910 as disproved (entry last updated on 31 August 2025). That label follows Erdős's 1982 report of counterexamples by M. E. Rudin under the continuum hypothesis. To our knowledge no proof that such a set has the homeomorphism property was ever written out: Rudin's 1958 theorem gives a connected plane set whose nondegenerate connected subsets have countable complement, and it does not state that they are homeomorphic to the set.
* This repository gives, to our knowledge, the first written proof in ZFC that part (i) fails. The example with *k* = 1 lies in ℝ³, and the example with *k* = 2 in ℝ⁵ answers both parts at once. If the proof is confirmed, this is the step that moves the Formal Conjectures statement `erdos_910.parts.i`, now tagged `research open`, to solved (in the negative).
* Part (ii) alone already had a classical negative answer: Duda (1968) and Tymchatyn–Yang (2004). What is new is part (i), obtained here in the same example as part (ii) when *k* = 2.

**Correction in v2.2.** The EPAD reviewer of [wndbpu](https://erdosproblemaday.com/submission/wndbpu) pointed out that the two sites of a commitment could still be in the same ambient gap at installation in v2.1. A later use of one site in its opposite role could then invalidate the cutoff argument. We adopted a strengthened form of the suggested delay in [Lemma 6](paper.tex#L807-L861). At installation, each ambient gap excludes every low site except its own center, even before truncating at a band end. A site matched to itself is already used on both sides. A [self-paired gap](paper.tex#L774-L790) uses one template. The extra waiting is finite. Lemma 7 and §7 use the same conclusions.

**Version 2.** After three AI review passes, [paper.tex](paper.tex) folds the four expository points G1–G4 of the [verification guide](VERIFICATION-GUIDE-wndbpu.md) into the proof:
* G1, Lemma 6: a gap that is both a source and a target when the two bands overlap. Commitments are attached to ordered pairs of gaps.
* G2, Lemma 6: words of length one in the loop exclusion, including a request that pairs a band with itself in the opposite orientation.
* G3, Lemma 6: the choice of the finite initial segment, and a one-line proof that the high changes commute with the earlier motions, which gives the inverse fields.
* G4, Lemma 5: the exclusion neighborhood is forced on every template of the word, for the maps and their inverses.

It also adds references: Tymchatyn–Yang and Lelek for the second question; Moise, Henderson, Cook and Hoehn–Oversteegen for the compact analogue; Erdős's remark on three types; Kuratowski–Sierpiński; Charatonik–Dilks; the pinned Formal Conjectures file; the lefttosolve reductions; and Yi Yu's notes on plane sets. It adds one sentence on what is new. A "Changes in v2" note at the end of the paper lists the changes. No statement, construction or numbering of theorems, lemmas, sections or equations changed. The guide's line numbers refer to v1.

**Version 2.1.** Two AI reviews of the paper missed the installation gap that EPAD subsequently identified. See the v2.2 correction above. Version 2.1 writes out the short steps they flagged, again with no change to any statement, construction or numbering:
* §2: why a local translation permutes rational vectors (the inverse of each affine piece is rational);
* Lemma 3: why the middle region left by the two cuts stays in the given open set;
* Lemma 5: density of the gap images in the interval coordinates; a fresh end must differ from the other end of its arrow; unique reduced transport from an old point, by free reduction;
* Lemma 6: why the sets *A<sub>n</sub>* increase; definitions of whole and truncated gaps, of a pair of gaps carrying a commitment (a symmetric relation), and of active and passive levels; unique transport on the residual set *Z*; installed gaps never share an endpoint, so each break has two adjacent motions, both fixing its height;
* Lemma 7: splitting a sequence into finitely many parts; §7: distinct components have distinct attachments; §8: the dimension induction runs over all Euclidean spaces.

The "Changes in v2 and v2.1" note at the end of the paper lists these. [REVIEW-NOTES.md](REVIEW-NOTES.md) records the attacks that were tried and the answers.

**Where the PDF is.** The authoritative PDF of the current version (v2.2) is the `paper-pdf` artifact of the [check workflow](https://github.com/Javilop/erdos-910-connected-sets/actions/workflows/check.yml?query=branch%3Amain) run for the current commit.
* The job compiles `paper.tex` with `checks/build.sh`, which fails on any LaTeX warning or unresolved reference, and prints the PDF's SHA-256 in its log.
* Downloading an artifact needs a GitHub login. Artifacts expire after the repository's retention period, but `bash checks/build.sh` rebuilds the PDF at any time into `build/paper.pdf`.
* So that no committed PDF can ever disagree with the source, the repository no longer tracks `paper.pdf`. It has been removed from `SHA256SUMS` and from the files required by `checks/files.py`, which now fails if a `paper.pdf` is present.
* The v1 PDF remains at [commit 7428748](https://github.com/Javilop/erdos-910-connected-sets/blob/7428748599f71b72e815c056b4127bff12015196/paper.pdf), its last commit. It is byte-identical to the version of commit `4ab7513` that EPAD reviewed.

## What this means

A closed line segment can be cut down to an open interval. Both are connected, but the closed segment is compact and the open interval is not. So they have different topological types. Erdős asked whether, in any connected set with more than one point in Euclidean space, one can always find a connected part of a different type, ignoring singletons.

The example here defeats that test even if one can choose an arbitrary connected part, including parts that are not closed. A homeomorphism is a continuous bijection with continuous inverse. It need not preserve distances or extend to the surrounding space.

## Guide to the proof

The construction gives a single function on a branching tree. A point of its graph has both a position in the tree and a height in a second space. Connectedness of the graph above a subtree forces every one of a countable collection of terminal types to remain dense. This leaves enough choices to reconstruct the whole graph inside the surviving part.

| Step | Location | What needs to be checked |
| --- | --- | --- |
| Move the heights | §2, Lemma 2 | Distances to a dense set test convergence in both directions. A sequence of motions can match a marker to an arbitrary terminal height. |
| Recognize a connected part | §3, Lemmas 3–4 | Cutting off two directions forces dense terminals of each type. Conversely the graph intersection condition rules out a separation. |
| Choose one function | §§4–5, Lemmas 5–6 | The maps are prepared for every choice of dense types. A common ultrafilter and a forest condition exclude contradictory assignments on residual points. |
| Fit the pieces together | §§6–7, Lemma 7 | Every terminal is eventually used. Nested balls of vertical maps give continuity even across infinitely many distinct branches. |
| Measure and embed | §8 | The graph has dimension *k*. Intervals on countably many spines give the upper count. Deletions of redundant terminals give the lower count. |

The most delicate quantifier occurs in §§4–5. All heights have to be fixed **before** anyone chooses the connected part. At a common regular level, a hypothetical reduced cycle must follow prescribed sites. At the first later level at which a point separates from its site, the parent prescriptions are still eligible. The resulting unprescribed edge contradicts the forest condition.

## Removing one first-generation branch

[Worked example for §§5–7](https://github.com/Javilop/erdos-910-connected-sets/blob/4ab751369a36fa6c62d61f78da441f6c0cd9c188/paper.pdf)

**Pruning (§3).** Give the two original ends distinct marker heights, as permitted in §3. After $f$ is fixed, take $b$ to be the first enumerated branch site on the original spine $I=[0,1]$. Remove the component of $T\setminus\{b\}$ going into its attached child, including all descendants. Keep $b$ and call the remainder $S$. It is convex. Away from $b$ a sufficiently small neighborhood misses the removed direction. Near $b$ either surviving side contains true terminals of each marker height arbitrarily close to $b$. Thus Lemma 3 gives connectedness of $X_S$. Only $b$ changes order among surviving points, from three to two.

**The first arc (§§5–6).** Match $I$ in $T$ to the same oriented spine in $S$, with $h=\mathrm{id}$, $\delta=8$, and constant identity sequences at both ends. In Lemma 7 take $r=0$, so $r'=2$, $\lambda=2$ and $N(\mathrm{id},8)=0$. There are no spine changes. Use the same auxiliary cuts $u_j=u'_j$ on both sides, with $u_0<b<u_1$, tending to the ends as in §6. All $K_j=\mathrm{id}$. For $j\ne0$ take $\lambda_j=2^{-|j|}$ and choose the cuts toward each end so the closed bands avoid indices at most $N(\mathrm{id},\lambda_j)$, as in §6.

On the central band use Lemma 6 with increasing orientation and no support bound. The source types are branch and auxiliary sites. The target types are branch sites other than $b$, and auxiliary sites together with $b$. Both types remain dense (Lemma 4). The resulting map $\Phi$ necessarily sends an auxiliary site $a$ to $b$ and sends $b$ to a different branch site $b'$. No unused direction is due at $a\mapsto b$. The source child at $b$ now has a partner at $b'$.

**One extension and the inverse (§7).** Retain the parent ball $\mathcal B(\mathrm{id},8)$ for this one component pair, a permitted finite exception. List the source child’s distal terminal first. For its height $m$ choose a true terminal of height $m$ in the target component at $b'$. Match the attachment-to-terminal arcs by Lemma 7 with constant motions $g_b$ and $\mathrm{id}$ at their respective ends. Here $r=2$ suffices since $D\le1$. Continue the nested-ball and earliest-terminal procedure of §7 on both sides. It exhausts the two trees. Equations (4)–(5) give graph continuity along arcs, and (6) with (1) and (5) gives it in both directions across distinct shrinking components. The inverse gives the homeomorphism

$$
X_S\longrightarrow X,\qquad (s,f(s))\longmapsto
(\Phi^{-1}s,f(\Phi^{-1}s)).
$$

This example illustrates the construction for one pruning. The general back-and-forth and continuity arguments are in the paper.

## Conventions and inverse estimates in §§4–5

Version 2 of the paper folds these three points into the proof of Lemma 6 (G1–G3 in the guide). They are kept here for readers of v1.

**A gap can have two roles.** In one provisional match keep a separate source list and target list. A commitment is attached to an ordered *pair* of corresponding gaps. Even for identical bands the two copies have separate lists. For instance, if a source site $b_j$ has target $b_l$, the source copy of $b_l$ may still need an image. Refining a given site away from previously committed sites uses only its own list. There are finitely many of them at each turn, so the mesh estimate suffices. The partner gap of a free gap is free by construction. A gap paired with itself has one ordered pair and one template. See the v2.2 correction above for the separate requirement at installation.

**A word of length one.** Each template edge has two formal orientations, even if it is a loop. A reversal means following the same edge with the opposite orientation. Going round a loop once therefore gives a closed walk without backtracking, also at the cyclic join. The argument at the first separating level excludes an unprescribed loop just as it excludes a longer reduced return. The two end preparations are made before the interior turns. An unrestricted change can be needed only in a region still carrying the original background. After the first installation on a chain the clearance rule makes every subsequent correction a high one.

**Finite prefixes for both directions.** Use construction order within a fixed match. For any height $A$, a cutoff $s\le A$ requires a bounded site index on at least one side. Each such site is used once per side. Take a finite prefix through all unrestricted changes and all changes with $s\le A$, enlarged to include the event at the specified point as in the proof. In a nested sequence the clearance rule puts each later cutoff above earlier cutoffs. If $a_{i+1}=b_i a_i$ is a later change then $a_i$ fixes $H_{s_i}$ pointwise. Hence $a_{i+1}^{-1}=b_i^{-1}a_i^{-1}$. Iterating, both the forward field and its inverse are obtained from the corresponding finite fields by postcompositions supported above $A$. Local stabilization gives the same conclusion on infinite chains. For any finite family of tests take $A>1+\max_i v(a_i^{\rm test})$, where $a_i^{\rm test}$ are their anchors. Lemma 2(a) makes each retained test identical on every input for the finite and limiting fields in both directions. This is the inverse argument in (5).

## Prior results and scope

- Erdős posed the questions in [1944, pp. 445–446](https://users.renyi.hu/~p_erdos/1944-06.pdf) and described them again in [1982, p. 77](https://users.renyi.hu/~p_erdos/1982-33.pdf). The latter attributes counterexamples under the continuum hypothesis to Mary Ellen Rudin. [Rudin's 1958 theorem, p. 15](https://doi.org/10.4064/fm-46-1-15-24) concerns countable complements. It does not state the homeomorphism conclusion.
- The counting question by itself has a prior negative answer. See [R. Duda, Theorems 2 and 6](https://doi.org/10.4064/fm-63-3-295-309), [Tymchatyn and Yang, Example 5.1](https://www.math.uh.edu/~hjm/Vol30-3.html), based on a construction of Lelek (1967), and [nickpon's separate treatment of part (ii)](https://github.com/lefttosolve2/open-math-agents/pull/160317), merged on 4 December 2026. The construction here imposes the homeomorphism property at the same time and uses no continuum hypothesis.
- To our knowledge no earlier ZFC answer to the first question was known. In the plane it remains open. Yi Yu's notes ([1](https://doi.org/10.5281/zenodo.24739281), [2](https://doi.org/10.5281/zenodo.24767400)) prove positive results for restricted classes of plane sets, and [lefttosolve](https://lefttosolve.com/p/Erdos910.erdos_910.parts.i) records partial reductions with Lean proofs. For continua the question is different: the nondegenerate hereditarily equivalent plane continua are the arc and the pseudo-arc ([Hoehn–Oversteegen](https://doi.org/10.1016/j.aim.2020.107131)).
- For the precise distinction between the two questions and the conditional countable-complement theorem see [Formal Conjectures, 910.lean](https://github.com/google-deepmind/formal-conjectures/blob/d8c875bc4282592426f1349468c5efd4c87c9db6/FormalConjectures/ErdosProblems/910.lean). The second question uses the dimension of the set itself.

## Verification and attribution

This is a written mathematical proof. We make no claim of Lean verification of the full construction or of certification by a problem tracker. The paper is self-contained apart from standard background theorems. No numerical experiment or additional manuscript is required.

The earlier AI reviews recorded in [REVIEW-NOTES.md](REVIEW-NOTES.md) predate the gap identified by EPAD. The v2.2 correction above supersedes their assessment of this step. A human topologist's reading of the forcing paragraph in the proof of Lemma 5 and of the two-match scheduling in Lemma 6 would be very welcome.

A separate [verification guide for §§4–7](VERIFICATION-GUIDE-wndbpu.md) gives line-by-line derivations of the steps stated briefly there. It comes with Lean lemmas for the finite and algebraic steps in [`formal/`](formal/README.md) and finite numerical checks in `checks/steps/`. These are aids for a referee. The proof is the written argument.

The [second reading](SECOND-READ-wndbpu.md) retains its historical references to v2.1 at commit 8c3d985 and points to the corrected installation rule in v2.2.

Javi Lopez directed the project. OpenAI Codex (GPT-6) developed the construction, drafted the paper and performed internal mathematical reviews. These reviews used AI throughout. Anthropic Claude prepared the verification guide, the Lean lemmas in `formal/` and their GitHub Actions job, and the finite checks in `checks/steps/`. Claude also prepared v2 of the article from three AI review passes, v2.1 from a review of the paper alone and a red-team pass, and the review notes. OpenAI Codex prepared the v2.2 correction and the corresponding updates to both reading guides.

To check the files, run `python3 checks/files.py`. To compile the paper in a temporary directory, with the result copied to `build/paper.pdf`, run `bash checks/build.sh` with Tectonic or pdfLaTeX, the article's LaTeX packages and Poppler installed. GitHub Actions performs both checks and uploads the PDF as the `paper-pdf` artifact. They verify the document and its reproducibility, not the mathematical argument. A second job builds the Lean lemmas in `formal/` and checks their axioms and their kernel replay, as described in [formal/README.md](formal/README.md). The v1 PDF was compiled with Tectonic, and the v2 artifact with pdfLaTeX. TeX engines may produce different pagination.

The [article and explanatory text](LICENSE-DATA) are distributed under CC BY 4.0. The [build scripts](LICENSE) use the MIT license.
