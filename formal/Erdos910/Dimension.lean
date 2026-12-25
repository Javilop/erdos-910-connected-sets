/-
Erdős 910 paper (Javilop/erdos-910-connected-sets, commit 4ab7513), Section 8, "Lower bound":

  "Take a nonempty compact clopen piece `Q` of some `C_n` in a spine interior. In the root take
  `K = [0,1]^k × {√2}`, a cube missing all markers. Put `A = Q × K` and `Z_0 = X ∩ A`. Every
  relative `G_δ` set in `A` containing `Z_0` contains `{x} × K` for some `x ∈ Q`. Indeed its
  complement is a countable union of compact sets missing the graph. By (3) each projects to a
  nowhere dense subset of `Q`. Apply Baire's theorem."
  "... Then `(⋃ U_i) \ ⋃_{|I| = k+1} ⋂_{i ∈ I} U_i` is a relative `G_δ` set containing `Z_0`,
  being the difference of two open sets in a metric space. It contains a whole fiber
  `{x} × K`. Restricting the `U_i` to this fiber gives the forbidden refinement."

Covering dimension itself is not in Mathlib; we formalise the two displayed steps.  The cube is
an arbitrary compact `K ⊆ W` missing the markers; `Q` carries the graph test (3).
-/
import Erdos910.Connectivity

open Set Topology Filter

namespace Erdos910

section Fibre

variable {Q W : Type*} [TopologicalSpace Q] [TopologicalSpace W]

/-- "Every relative `G_δ` set in `A = Q × K` containing `Z_0` contains `{x} × K` for some
`x ∈ Q`." -/
theorem gdelta_contains_fibre [CompactSpace Q] [T2Space Q] [Nonempty Q] (f : Q → W)
    {M : Set W} (htest : GraphTest f M) {K : Set W} (hK : IsCompact K) (hKM : Disjoint K M)
    (g : ℕ → Set (Q × W)) (hg : ∀ n, IsOpen (g n))
    (hZ : ∀ x, f x ∈ K → ∀ n, (x, f x) ∈ g n) :
    ∃ x, ∀ y ∈ K, ∀ n, (x, y) ∈ g n := by
  set C : ℕ → Set (Q × W) := fun n => (univ ×ˢ K) \ g n with hCdef
  have hCc : ∀ n, IsCompact (C n) := fun n => (isCompact_univ.prod hK).diff (hg n)
  have hCM : ∀ n, C n ⊆ univ ×ˢ Mᶜ := by
    rintro n ⟨x, y⟩ ⟨⟨-, hy⟩, -⟩
    exact ⟨trivial, fun hyM => Set.disjoint_left.1 hKM hy hyM⟩
  have hclosed : ∀ n, IsClosed (Prod.fst '' C n) := fun n =>
    ((hCc n).image continuous_fst).isClosed
  have hnd : ∀ n, IsNowhereDense (Prod.fst '' C n) := by
    intro n
    rw [(hclosed n).isNowhereDense_iff]
    by_contra hne
    obtain ⟨x, hx⟩ := htest (C n) (hCc n) (hCM n) (nonempty_iff_ne_empty.2 hne)
    exact hx.2 (hZ x hx.1.2 n)
  have hint : interior (⋃ n, Prod.fst '' C n) = ∅ := interior_iUnion_of_isClosed hclosed hnd
  obtain ⟨x, hx⟩ : ∃ x, x ∉ ⋃ n, Prod.fst '' C n := by
    by_contra hall
    push Not at hall
    have : (⋃ n, Prod.fst '' C n) = univ := eq_univ_of_forall hall
    rw [this, interior_univ] at hint
    exact (univ_nonempty : (univ : Set Q).Nonempty).ne_empty hint
  refine ⟨x, fun y hy n => ?_⟩
  by_contra hxy
  exact hx (mem_iUnion.2 ⟨n, ⟨(x, y), ⟨⟨trivial, hy⟩, hxy⟩, rfl⟩⟩)

end Fibre

/-- The fibre step of the lower bound `dim X ≥ k`: if finitely many open sets `U_i` cover
`Z_0` with multiplicity at most `k` on `Z_0` (no point of `Z_0` lies in `k+1` of them), then
on some whole fibre `{x} × K` they still cover with multiplicity at most `k`. -/
theorem fibre_cover_of_low_multiplicity {Q W : Type*} [MetricSpace Q] [MetricSpace W]
    [CompactSpace Q] [Nonempty Q] (f : Q → W) {M : Set W} (htest : GraphTest f M) {K : Set W}
    (hK : IsCompact K) (hKM : Disjoint K M) {r k : ℕ} (U : Fin r → Set (Q × W))
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, f x ∈ K → ∃ i, (x, f x) ∈ U i)
    (hmult : ∀ x, f x ∈ K → ∀ I : Finset (Fin r), I.card = k + 1 → ∃ i ∈ I, (x, f x) ∉ U i) :
    ∃ x, (∀ y ∈ K, ∃ i, (x, y) ∈ U i) ∧
      ∀ y ∈ K, ∀ I : Finset (Fin r), I.card = k + 1 → ∃ i ∈ I, (x, y) ∉ U i := by
  classical
  set B : Set (Q × W) := ⋃ I ∈ {I : Finset (Fin r) | I.card = k + 1}, ⋂ i ∈ I, U i with hBdef
  have hBo : IsOpen B := isOpen_biUnion fun I _ => isOpen_biInter_finset fun i _ => hU i
  set G : Set (Q × W) := (⋃ i, U i) \ B with hGdef
  have hGδ : IsGδ G := (isOpen_iUnion hU).isGδ.inter hBo.isClosed_compl.isGδ
  obtain ⟨g, hgo, hgeq⟩ := isGδ_iff_eq_iInter_nat.1 hGδ
  have hmemG : ∀ p, p ∈ G ↔ ∀ n, p ∈ g n := by
    intro p
    rw [hgeq, mem_iInter]
  have hZ : ∀ x, f x ∈ K → ∀ n, (x, f x) ∈ g n := by
    intro x hx
    rw [← hmemG]
    refine ⟨mem_iUnion.2 (hcov x hx), ?_⟩
    simp only [hBdef, mem_iUnion, mem_iInter, not_exists, not_forall]
    intro I hI
    obtain ⟨i, hi, hni⟩ := hmult x hx I hI
    exact ⟨i, hi, hni⟩
  obtain ⟨x, hx⟩ := gdelta_contains_fibre f htest hK hKM g hgo hZ
  have hxG : ∀ y ∈ K, (x, y) ∈ G := fun y hy => (hmemG _).2 (hx y hy)
  refine ⟨x, fun y hy => mem_iUnion.1 (hxG y hy).1, fun y hy I hI => ?_⟩
  have hnB := (hxG y hy).2
  simp only [hBdef, mem_iUnion, mem_iInter, not_exists, not_forall] at hnB
  obtain ⟨i, hi, hni⟩ := hnB I hI
  exact ⟨i, hi, hni⟩

end Erdos910
