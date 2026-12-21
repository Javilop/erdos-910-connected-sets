# Connected Euclidean sets with a single nondegenerate connected type

**Javi Lopez · December 2026**  
[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Document checks](https://github.com/Javilop/erdos-910-connected-sets/actions) · [Erdős #910](https://www.erdosproblems.com/910)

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

## Prior results and scope

- Erdős posed the questions in [1944, pp. 445–446](https://users.renyi.hu/~p_erdos/1944-06.pdf) and described them again in [1982, p. 77](https://users.renyi.hu/~p_erdos/1982-33.pdf). The latter attributes counterexamples under the continuum hypothesis to Mary Ellen Rudin. [Rudin's 1958 theorem, p. 15](https://doi.org/10.4064/fm-46-1-15-24) concerns countable complements. It does not state the homeomorphism conclusion.
- The counting question by itself has a prior negative answer. See [R. Duda, Theorems 2 and 6](https://doi.org/10.4064/fm-63-3-295-309), and [nickpon's separate treatment of part (ii)](https://github.com/lefttosolve2/open-math-agents/pull/160317). The construction here imposes the homeomorphism property at the same time and uses no continuum hypothesis.
- For the precise distinction between the two questions and the conditional countable-complement theorem see [Formal Conjectures, 910.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/910.lean). The second question uses the dimension of the set itself.

## Verification and attribution

This is a written mathematical proof. It makes no claim of Lean verification, external review, or certification by any problem tracker. The paper is self-contained apart from standard background theorems. No numerical experiment or additional manuscript is required.

Javi Lopez directed the project. OpenAI Codex (GPT-6) developed the construction, drafted the paper and performed internal mathematical reviews. These reviews used AI throughout.

To check the files, run `python3 checks/files.py`. To compile the paper in a temporary directory, run `bash checks/build.sh` with pdfLaTeX, the article's LaTeX packages and Poppler installed. GitHub Actions performs both checks. They verify the document and its reproducibility, not the mathematical argument. The distributed PDF was compiled with Tectonic. TeX engines may produce different pagination.

The [article and explanatory text](LICENSE-DATA) are distributed under CC BY 4.0. The [build scripts](LICENSE) use the MIT license.
