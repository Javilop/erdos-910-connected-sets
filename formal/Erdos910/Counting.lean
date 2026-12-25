/-
Erdős 910 paper (Javilop/erdos-910-connected-sets, commit 4ab7513), Section 8, "Cardinality":

"Each connected subset projects to a convex set and is determined by that projection. Its
intersection in the base with each of the countably many spines is an interval, allowing empty
and singleton intervals. This gives at most `𝔠^ℵ₀ = 𝔠` choices. Conversely reserve a dense set
of true terminals of each marker height while leaving infinitely many terminals unreserved ...
Delete any subset of the unreserved terminals. ... The `𝔠` distinct choices give nondegenerate
connected subsets."

We formalise the cardinal arithmetic.  The tree facts (a connected subset meets each spine in
an interval; deleting unreserved terminals keeps a nondegenerate connected graph, by Lemma 3)
enter as the hypotheses `hconv` and `hN`.
-/
import Mathlib

open Set Cardinal

namespace Erdos910

/-- The order-convex hull of a set. -/
def ordHull {α : Type*} [Preorder α] (C : Set α) : Set α :=
  {x | ∃ a ∈ C, ∃ b ∈ C, a ≤ x ∧ x ≤ b}

/-- Every interval of `ℝ` (open, closed, half-open, a ray, a point or empty) is the convex hull
of a countable subset. -/
theorem exists_countable_ordHull_eq {s : Set ℝ} (hs : s.OrdConnected) :
    ∃ C : Set ℝ, C.Countable ∧ ordHull C = s := by
  obtain ⟨t, htc, hts, hst⟩ := TopologicalSpace.exists_countable_dense_subset s
  set E : Set ℝ := s ∩ lowerBounds s ∪ s ∩ upperBounds s with hEdef
  have hE : E.Countable := by
    apply Set.Countable.union
    · apply Set.Subsingleton.countable
      intro x hx y hy
      exact le_antisymm (hx.2 hy.1) (hy.2 hx.1)
    · apply Set.Subsingleton.countable
      intro x hx y hy
      exact le_antisymm (hy.2 hx.1) (hx.2 hy.1)
  have hCs : t ∪ E ⊆ s := by
    rintro x (hx | (hx | hx))
    · exact hts hx
    · exact hx.1
    · exact hx.1
  refine ⟨t ∪ E, htc.union hE, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨a, ha, b, hb, hax, hxb⟩
    exact hs.out (hCs ha) (hCs hb) ⟨hax, hxb⟩
  · intro x hx
    by_cases hlow : x ∈ lowerBounds s
    · have : x ∈ t ∪ E := Or.inr (Or.inl ⟨hx, hlow⟩)
      exact ⟨x, this, x, this, le_rfl, le_rfl⟩
    by_cases hup : x ∈ upperBounds s
    · have : x ∈ t ∪ E := Or.inr (Or.inr ⟨hx, hup⟩)
      exact ⟨x, this, x, this, le_rfl, le_rfl⟩
    simp only [lowerBounds, upperBounds, mem_ofPred_eq, not_forall, not_le] at hlow hup
    obtain ⟨y, hy, hyx⟩ := hlow
    obtain ⟨z, hz, hxz⟩ := hup
    have h1 : (Ioo y x ∩ t).Nonempty := by
      obtain ⟨r, hr⟩ := nonempty_Ioo.2 hyx
      exact mem_closure_iff.1 (hst (hs.out hy hx ⟨hr.1.le, hr.2.le⟩)) _ isOpen_Ioo hr
    have h2 : (Ioo x z ∩ t).Nonempty := by
      obtain ⟨r, hr⟩ := nonempty_Ioo.2 hxz
      exact mem_closure_iff.1 (hst (hs.out hx hz ⟨hr.1.le, hr.2.le⟩)) _ isOpen_Ioo hr
    obtain ⟨a, ha, hat⟩ := h1
    obtain ⟨b, hb, hbt⟩ := h2
    exact ⟨a, Or.inl hat, b, Or.inl hbt, ha.2.le, hb.1.le⟩

/-- There are at most `𝔠` intervals in `ℝ`. -/
theorem card_ordConnected_le : #{s : Set ℝ // s.OrdConnected} ≤ 𝔠 := by
  choose C hCc hC using fun s : {s : Set ℝ // s.OrdConnected} => exists_countable_ordHull_eq s.2
  have hinj : Function.Injective
      (fun s => (⟨C s, Cardinal.mk_le_aleph0_iff.2 (hCc s).to_subtype⟩ :
        {t : Set ℝ // #t ≤ ℵ₀})) := by
    intro s s' h
    apply Subtype.ext
    have h' : C s = C s' := congrArg Subtype.val h
    rw [← hC s, ← hC s', h']
  calc #{s : Set ℝ // s.OrdConnected} ≤ #{t : Set ℝ // #t ≤ ℵ₀} := mk_le_of_injective hinj
    _ ≤ #ℝ ^ ℵ₀ := mk_bounded_set_le_of_infinite ℝ ℵ₀
    _ = 𝔠 := by rw [mk_real, continuum_power_aleph0]

/-- **Cardinality (paper §8), abstract form.**  Let the base `T` be covered by countably many
spines `σ i` parametrised by `[0,1]`.  Let `𝒞` be a family of subsets of `T` each meeting every
spine in an interval (`hconv`), and suppose that deleting any subset of a countably infinite
set `N` of unreserved terminals gives a member of `𝒞` (`hN`).  Then `#𝒞 = 𝔠`. -/
theorem card_eq_continuum {T ι : Type} [Countable ι] (σ : ι → ℝ → T)
    (hcover : ∀ x, ∃ i, ∃ r ∈ Icc (0 : ℝ) 1, σ i r = x)
    (𝒞 : Set (Set T)) (hconv : ∀ S ∈ 𝒞, ∀ i, (σ i ⁻¹' S ∩ Icc 0 1).OrdConnected)
    (N : Set T) (hNc : N.Countable) (hNi : N.Infinite) (hN : ∀ A ⊆ N, Aᶜ ∈ 𝒞) :
    #𝒞 = 𝔠 := by
  apply le_antisymm
  · -- at most `𝔠^ℵ₀ = 𝔠`: a member of `𝒞` is determined by its spine intervals
    let Φ : 𝒞 → ι → {s : Set ℝ // s.OrdConnected} :=
      fun S i => ⟨σ i ⁻¹' (S : Set T) ∩ Icc 0 1, hconv S S.2 i⟩
    have hΦ : Function.Injective Φ := by
      intro S S' h
      apply Subtype.ext
      have key : ∀ i, σ i ⁻¹' (S : Set T) ∩ Icc 0 1 = σ i ⁻¹' (S' : Set T) ∩ Icc 0 1 :=
        fun i => congrArg Subtype.val (congrFun h i)
      ext x
      obtain ⟨i, r, hr, rfl⟩ := hcover x
      constructor
      · intro hx
        have : r ∈ σ i ⁻¹' (S : Set T) ∩ Icc 0 1 := ⟨hx, hr⟩
        rw [key i] at this
        exact this.1
      · intro hx
        have : r ∈ σ i ⁻¹' (S' : Set T) ∩ Icc 0 1 := ⟨hx, hr⟩
        rw [← key i] at this
        exact this.1
    calc #𝒞 ≤ #(ι → {s : Set ℝ // s.OrdConnected}) := mk_le_of_injective hΦ
      _ = #{s : Set ℝ // s.OrdConnected} ^ #ι := by rw [mk_arrow, lift_id, lift_id]
      _ ≤ 𝔠 ^ #ι := power_le_power_right card_ordConnected_le
      _ ≤ 𝔠 ^ ℵ₀ := power_le_power_left continuum_ne_zero (mk_le_aleph0_iff.2 inferInstance)
      _ = 𝔠 := continuum_power_aleph0
  · -- at least `2^ℵ₀ = 𝔠`: delete any subset of the unreserved terminals
    let Ψ : Set N → 𝒞 := fun A => ⟨(Subtype.val '' A)ᶜ, hN _ (Subtype.coe_image_subset N A)⟩
    have hΨ : Function.Injective Ψ := by
      intro A A' h
      have h' : (Subtype.val '' A)ᶜ = (Subtype.val '' A')ᶜ := congrArg Subtype.val h
      exact Subtype.val_injective.image_injective (compl_injective h')
    have : Countable N := hNc.to_subtype
    have : Infinite N := hNi.to_subtype
    calc 𝔠 = 2 ^ ℵ₀ := two_power_aleph0.symm
      _ = #(Set N) := by rw [mk_set, mk_eq_aleph0 N]
      _ ≤ #𝒞 := mk_le_of_injective hΨ

/-- "Each connected subset ... is determined by that projection": a subset of the graph of `f`
is the graph of `f` over its first projection. -/
theorem eq_graph_of_subset_graph {S W : Type*} (f : S → W) {Y : Set (S × W)}
    (hY : Y ⊆ range fun x => (x, f x)) : Y = (fun x => (x, f x)) '' (Prod.fst '' Y) := by
  ext p
  constructor
  · intro hp
    obtain ⟨x, rfl⟩ := hY hp
    exact ⟨x, ⟨_, hp, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨q, hq, rfl⟩, rfl⟩
    obtain ⟨y, rfl⟩ := hY hq
    exact hq

/-- **Theorem 1 (ii) cardinal count.**  If `𝒴` is a family of subsets of the graph `X` of
`f : S → W` (the nondegenerate connected subsets) whose projections meet every spine in an
interval, and the graph over the complement of any set of unreserved terminals belongs to `𝒴`
(Lemma 3), then `𝒴` has exactly continuum many members. -/
theorem card_connected_subsets_eq_continuum {S W ι : Type} [Countable ι] (f : S → W)
    (𝒴 : Set (Set (S × W))) (h𝒴 : ∀ Y ∈ 𝒴, Y ⊆ range fun x => (x, f x))
    (σ : ι → ℝ → S) (hcover : ∀ x, ∃ i, ∃ r ∈ Icc (0 : ℝ) 1, σ i r = x)
    (hconv : ∀ Y ∈ 𝒴, ∀ i, (σ i ⁻¹' (Prod.fst '' Y) ∩ Icc 0 1).OrdConnected)
    (N : Set S) (hNc : N.Countable) (hNi : N.Infinite)
    (hN : ∀ A ⊆ N, (fun x => (x, f x)) '' Aᶜ ∈ 𝒴) :
    #𝒴 = 𝔠 := by
  have hinj : InjOn (fun Y : Set (S × W) => Prod.fst '' Y) 𝒴 := by
    intro Y hY Y' hY' h
    rw [eq_graph_of_subset_graph f (h𝒴 Y hY), eq_graph_of_subset_graph f (h𝒴 Y' hY')]
    simp only at h
    rw [h]
  rw [← mk_image_eq_of_injOn _ _ hinj]
  refine card_eq_continuum σ hcover _ ?_ N hNc hNi ?_
  · rintro _ ⟨Y, hY, rfl⟩ i
    exact hconv Y hY i
  · intro A hA
    refine ⟨_, hN A hA, ?_⟩
    ext x
    simp

end Erdos910
