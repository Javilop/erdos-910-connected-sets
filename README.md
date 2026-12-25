# Connected Euclidean sets with a single nondegenerate connected type

**Javi Lopez · December 2026**  
[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Public checks](https://github.com/Javilop/erdos-910-connected-sets/actions) · [Erdős #910](https://www.erdosproblems.com/910)

For each positive integer *k*, the paper constructs in ZFC a connected subset of Euclidean space of dimension *2k* + 1. The set itself has dimension *k*. Every connected subset with at least two points is homeomorphic to the entire set, and there are exactly continuum many such subsets.

Taking *k* = 2 gives a single example in five-dimensional space for both questions. The first property already holds for the example with *k* = 1 in three-dimensional space. There is no claim of a planar example.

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

**A gap can have two roles.** In one provisional match keep a separate source list and target list. A commitment is attached to an ordered *pair* of corresponding gaps. Even for identical bands the two copies have separate lists. For instance, if a source site $b_j$ has target $b_l$, the source copy of $b_l$ may still need an image. Refining a given site away from previously committed sites uses only its own list. There are finitely many of them at each turn, so the mesh estimate suffices. The partner gap of a free gap is free by construction.

**A word of length one.** Each template edge has two formal orientations, even if it is a loop. A reversal means following the same edge with the opposite orientation. Going round a loop once therefore gives a closed walk without backtracking, also at the cyclic join. The argument at the first separating level excludes an unprescribed loop just as it excludes a longer reduced return. The two end preparations are made before the interior turns. An unrestricted change can be needed only in a region still carrying the original background. After the first installation on a chain the clearance rule makes every subsequent correction a high one.

**Finite prefixes for both directions.** Use construction order within a fixed match. For any height $A$, a cutoff $s\le A$ requires a bounded site index on at least one side. Each such site is used once per side. Take a finite prefix through all unrestricted changes and all changes with $s\le A$, enlarged to include the event at the specified point as in the proof. In a nested sequence the clearance rule puts each later cutoff above earlier cutoffs. If $a_{i+1}=b_i a_i$ is a later change then $a_i$ fixes $H_{s_i}$ pointwise. Hence $a_{i+1}^{-1}=b_i^{-1}a_i^{-1}$. Iterating, both the forward field and its inverse are obtained from the corresponding finite fields by postcompositions supported above $A$. Local stabilization gives the same conclusion on infinite chains. For any finite family of tests take $A>1+\max_i v(a_i^{\rm test})$, where $a_i^{\rm test}$ are their anchors. Lemma 2(a) makes each retained test identical on every input for the finite and limiting fields in both directions. This is the inverse argument in (5).

## Prior results and scope

- Erdős posed the questions in [1944, pp. 445–446](https://users.renyi.hu/~p_erdos/1944-06.pdf) and described them again in [1982, p. 77](https://users.renyi.hu/~p_erdos/1982-33.pdf). The latter attributes counterexamples under the continuum hypothesis to Mary Ellen Rudin. [Rudin's 1958 theorem, p. 15](https://doi.org/10.4064/fm-46-1-15-24) concerns countable complements. It does not state the homeomorphism conclusion.
- The counting question by itself has a prior negative answer. See [R. Duda, Theorems 2 and 6](https://doi.org/10.4064/fm-63-3-295-309), and [nickpon's separate treatment of part (ii)](https://github.com/lefttosolve2/open-math-agents/pull/160317). The construction here imposes the homeomorphism property at the same time and uses no continuum hypothesis.
- For the precise distinction between the two questions and the conditional countable-complement theorem see [Formal Conjectures, 910.lean](https://github.com/google-deepmind/formal-conjectures/blob/d8c875bc4282592426f1349468c5efd4c87c9db6/FormalConjectures/ErdosProblems/910.lean). The second question uses the dimension of the set itself.

## Verification and attribution

This is a written mathematical proof. It makes no claim of Lean verification, external review, or certification by any problem tracker. The paper is self-contained apart from standard background theorems. No numerical experiment or additional manuscript is required.

A separate [verification guide for §§4–7](VERIFICATION-GUIDE-wndbpu.md) gives line-by-line derivations of the steps stated briefly there. It comes with Lean lemmas for the finite and algebraic steps in [`formal/`](formal/README.md) and finite numerical checks in `checks/steps/`. These are aids for a referee. The proof is the written argument.

Javi Lopez directed the project. OpenAI Codex (GPT-6) developed the construction, drafted the paper and performed internal mathematical reviews. These reviews used AI throughout. Anthropic Claude prepared the verification guide, the Lean lemmas in `formal/` and their GitHub Actions job, and the finite checks in `checks/steps/`.

To check the files, run `python3 checks/files.py`. To compile the paper in a temporary directory, run `bash checks/build.sh` with pdfLaTeX, the article's LaTeX packages and Poppler installed. GitHub Actions performs both checks. They verify the document and its reproducibility, not the mathematical argument. A second job builds the Lean lemmas in `formal/` and checks their axioms and their kernel replay, as described in [formal/README.md](formal/README.md). The distributed PDF was compiled with Tectonic. TeX engines may produce different pagination.

The [article and explanatory text](LICENSE-DATA) are distributed under CC BY 4.0. The [build scripts](LICENSE) use the MIT license.
