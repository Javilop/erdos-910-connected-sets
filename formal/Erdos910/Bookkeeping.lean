/-
Erdős 910 paper (Javilop/erdos-910-connected-sets, commit 4ab7513): discrete bookkeeping in
Sections 5 and 7.

* Lemma 6, "Preparing the templates": "Choose increasing finite sets `A_n` exhausting `B` such
  that distinct members of `A_n` lie in distinct `(n-1)`-gaps. Take, for instance, the longest
  initial segment of length at most `n` with this property. The mesh estimate proves
  exhaustion."
* Lemma 6, "A common set of regular levels": "The two sets of passive levels partition a
  cofinite tail. Retain the match whose passive levels belong to `U`." and "Choose a common
  passive level `n` for the finitely many requests in it. The intersection belongs to `U` and
  is unbounded."
* Section 7, "Unused directions and their balls": "Their least indices `m_i` on either side
  together tend to infinity, since the components are disjoint on each side and bounded indices
  occur only finitely often."
-/
import Mathlib

open Filter Set Function

namespace Erdos910.Bookkeeping

section InitialSegments

/-- `sep n i j`: the sites `b_i, b_j` lie in distinct `(n-1)`-gaps.  `L n` is the length of
the longest initial segment of length at most `n` that is pairwise separated at stage `n`. -/
noncomputable def segLen (sep : ℕ → ℕ → ℕ → Prop) (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun L => ∀ i j, i < j → j < L → sep n i j) n

/-- The sets `A_n = {b_i : i < L n}` increase and exhaust `B`, provided separation persists to
later stages (child gaps lie inside their parents) and every pair is eventually separated
(the gap mesh tends to zero). -/
theorem segLen_mono_and_exhausts (sep : ℕ → ℕ → ℕ → Prop)
    (hmono : ∀ n i j, sep n i j → sep (n + 1) i j)
    (hev : ∀ i j, i < j → ∃ N, sep N i j) :
    Monotone (segLen sep) ∧ ∀ m, ∃ n, m ≤ segLen sep n := by
  classical
  have hmono' : ∀ n n' i j, n ≤ n' → sep n i j → sep n' i j := by
    intro n n' i j hle h
    induction hle with
    | refl => exact h
    | step _ ih => exact hmono _ _ _ ih
  constructor
  · refine monotone_nat_of_le_succ fun n => ?_
    unfold segLen
    apply Nat.le_findGreatest (Nat.findGreatest_le n |>.trans (Nat.le_succ n))
    intro i j hij hj
    exact hmono _ _ _ (Nat.findGreatest_spec (P := fun L => ∀ i j, i < j → j < L → sep n i j)
      (m := 0) (Nat.zero_le _) (fun i j _ hj => absurd hj (Nat.not_lt_zero _)) i j hij hj)
  · intro m
    -- all pairs among the first `m` sites are separated from some stage on
    have hfin : ∃ N, ∀ i j, i < j → j < m → sep N i j := by
      induction m with
      | zero => exact ⟨0, fun i j _ hj => absurd hj (Nat.not_lt_zero _)⟩
      | succ m ih =>
        obtain ⟨N₀, hN₀⟩ := ih
        choose f hf using fun i (hi : i < m) => hev i m hi
        let N := N₀ + ∑ i ∈ (Finset.range m).attach, f i (Finset.mem_range.1 i.2)
        refine ⟨N, fun i j hij hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
        · exact hmono' _ _ _ _ (Nat.le_add_right _ _) (hN₀ i j hij hj')
        · refine hmono' _ _ _ _ ?_ (hf i hij)
          have : f i hij ≤ ∑ i ∈ (Finset.range j).attach, f i (Finset.mem_range.1 i.2) :=
            Finset.single_le_sum (f := fun i : (Finset.range j) => f i (Finset.mem_range.1 i.2))
              (fun _ _ => Nat.zero_le _) (Finset.mem_attach _ ⟨i, Finset.mem_range.2 hij⟩)
          omega
    obtain ⟨N, hN⟩ := hfin
    refine ⟨max N m, ?_⟩
    unfold segLen
    apply Nat.le_findGreatest (le_max_right _ _)
    intro i j hij hj
    exact hmono' _ _ _ _ (le_max_left _ _) (hN i j hij hj)

end InitialSegments

section Ultrafilter

variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
include hU

/-- "The two sets of passive levels partition a cofinite tail. Retain the match whose passive
levels belong to `U`." -/
theorem retained_mem (P₁ P₂ : Set ℕ) (htail : ∃ N, ∀ n, N ≤ n → n ∈ P₁ ∪ P₂) :
    P₁ ∈ U ∨ P₂ ∈ U := by
  obtain ⟨N, hN⟩ := htail
  have hIci : Ici N ∈ (U : Filter ℕ) :=
    hU (by rw [Nat.cofinite_eq_atTop]; exact Ici_mem_atTop N)
  exact Ultrafilter.union_mem_iff.1 (Filter.mem_of_superset hIci fun n hn => hN n hn)

/-- "Choose a common passive level `n` for the finitely many requests in it. The intersection
belongs to `U` and is unbounded." -/
theorem exists_common_level {ι : Type*} (s : Finset ι) (P : ι → Set ℕ)
    (hP : ∀ i ∈ s, P i ∈ U) (N : ℕ) : ∃ n, N ≤ n ∧ ∀ i ∈ s, n ∈ P i := by
  have hI : (⋂ i ∈ s, P i) ∈ (U : Filter ℕ) := (Filter.biInter_finset_mem s).2 hP
  have hIci : Ici N ∈ (U : Filter ℕ) :=
    hU (by rw [Nat.cofinite_eq_atTop]; exact Ici_mem_atTop N)
  obtain ⟨n, hn1, hn2⟩ := Filter.nonempty_of_mem (Filter.inter_mem hIci hI)
  exact ⟨n, hn1, fun i hi => mem_iInter₂.1 hn2 i hi⟩

end Ultrafilter

section LeastIndices

/-- Pairwise disjoint nonempty sets of site indices have least indices tending to infinity. -/
theorem tendsto_sInf_of_pairwise_disjoint {A : ℕ → Set ℕ} (hdisj : Pairwise (Disjoint on A))
    (hne : ∀ i, (A i).Nonempty) : Tendsto (fun i => sInf (A i)) atTop atTop := by
  rw [tendsto_atTop]
  intro K
  have hinj : InjOn (fun i => sInf (A i)) ((fun i => sInf (A i)) ⁻¹' Iio K) := by
    intro i _ j _ hij
    by_contra hne'
    have hi : sInf (A i) ∈ A i := Nat.sInf_mem (hne i)
    have hj : sInf (A j) ∈ A j := Nat.sInf_mem (hne j)
    simp only at hij
    rw [hij] at hi
    exact Set.disjoint_left.1 (hdisj hne') hi hj
  have hfin : ((fun i => sInf (A i)) ⁻¹' Iio K).Finite := (finite_Iio K).preimage hinj
  rw [← Nat.cofinite_eq_atTop]
  filter_upwards [hfin.compl_mem_cofinite] with i hi
  simpa using hi

/-- Section 7: with components disjoint on each side, the least indices on either side
together tend to infinity. -/
theorem tendsto_min_least_indices {A B : ℕ → Set ℕ} (hA : Pairwise (Disjoint on A))
    (hB : Pairwise (Disjoint on B)) (hAne : ∀ i, (A i).Nonempty) (hBne : ∀ i, (B i).Nonempty) :
    Tendsto (fun i => min (sInf (A i)) (sInf (B i))) atTop atTop := by
  rw [tendsto_atTop]
  intro K
  filter_upwards [(tendsto_sInf_of_pairwise_disjoint hA hAne).eventually_ge_atTop K,
    (tendsto_sInf_of_pairwise_disjoint hB hBne).eventually_ge_atTop K] with i h1 h2
  exact le_min h1 h2

end LeastIndices

end Erdos910.Bookkeeping
