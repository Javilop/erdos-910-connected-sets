/-
Erdős 910 paper (Javilop/erdos-910-connected-sets, commit 4ab7513), Lemma 5 (Simultaneous
maps), conclusion (c) and its proof in the step "Countable requirements":

  (c) "At a fixed level draw an edge for every internal gap matched by a regular template,
  remembering the template and its input gap. Any nonempty closed walk without immediate
  backtracking, also at the cyclic join, uses only prescribed edges."

  "Require the remaining undirected multigraph to be a forest, counting loops and parallel
  pairs as cycles. In adding an edge we may always keep one end fresh, outside `F` and outside
  the vertices of the finitely many arrows added so far. ... This forest condition suffices
  for (c)."

We formalise (c) from the invariant that the construction actually maintains: every
unprescribed edge is added at some stage `idx e` (one at a time), is not a loop, and has an end
`v ∉ F` that is not a vertex of any unprescribed edge added earlier.  Prescribed edges have
both ends in `F`.  The edge type `E` is arbitrary (parallel edges are allowed: edges remember
their template and input gap).  A closed walk of length `n > 0` is a map `Fin n → E × Bool`
(edge and direction), indices taken cyclically, so the "cyclic join" is built in.
-/
import Mathlib

namespace Erdos910.Forest

variable {V E : Type*} (src tgt : E → V)

/-- Start vertex of an oriented edge (`true`: from `src` to `tgt`). -/
def start (st : E × Bool) : V := if st.2 then src st.1 else tgt st.1

/-- End vertex of an oriented edge. -/
def finish (st : E × Bool) : V := if st.2 then tgt st.1 else src st.1

/-- The same edge traversed backwards. -/
def flip (st : E × Bool) : E × Bool := (st.1, !st.2)

variable {src tgt}

lemma start_mem (st : E × Bool) : start src tgt st = src st.1 ∨ start src tgt st = tgt st.1 := by
  unfold start; cases st.2 <;> simp

lemma finish_mem (st : E × Bool) :
    finish src tgt st = src st.1 ∨ finish src tgt st = tgt st.1 := by
  unfold finish; cases st.2 <;> simp

lemma start_or_finish_eq {e : E} {b : Bool} {v : V} (hv : v = src e ∨ v = tgt e) :
    start src tgt (e, b) = v ∨ finish src tgt (e, b) = v := by
  unfold start finish
  cases b <;> rcases hv with rfl | rfl <;> simp

lemma eq_not_of_start_eq_finish {e : E} (hne : src e ≠ tgt e) {b b' : Bool}
    (h : start src tgt (e, b') = finish src tgt (e, b)) : b' = !b := by
  unfold start finish at h
  cases b <;> cases b' <;> simp_all [eq_comm]

/-- **Lemma 5 (c).**  Under the freshness invariant of the construction, every nonempty
closed walk without immediate backtracking (also at the cyclic join) uses only prescribed
edges. -/
theorem closed_walk_uses_only_prescribed
    {F : Set V} {P : Set E} (hP : ∀ e ∈ P, src e ∈ F ∧ tgt e ∈ F)
    (idx : E → ℕ) (hidx : ∀ e e', e ∉ P → e' ∉ P → idx e = idx e' → e = e')
    (hfresh : ∀ e ∉ P, src e ≠ tgt e ∧ ∃ v, (v = src e ∨ v = tgt e) ∧ v ∉ F ∧
        ∀ e' ∉ P, idx e' < idx e → src e' ≠ v ∧ tgt e' ≠ v)
    {n : ℕ} [NeZero n] (w : Fin n → E × Bool)
    (hchain : ∀ i, finish src tgt (w i) = start src tgt (w (i + 1)))
    (hnb : ∀ i, w (i + 1) ≠ flip (w i)) :
    ∀ i, (w i).1 ∈ P := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨i₀, hi₀⟩ := hcon
  set s : Finset (Fin n) := Finset.univ.filter fun i => (w i).1 ∉ P with hsdef
  have hsne : s.Nonempty := ⟨i₀, by simp [hsdef, hi₀]⟩
  obtain ⟨i, his, hmax⟩ := Finset.exists_max_image s (fun i => idx (w i).1) hsne
  have hiP : (w i).1 ∉ P := by simpa [hsdef] using his
  obtain ⟨hloop, v, hv, hvF, hvfresh⟩ := hfresh _ hiP
  -- an edge of the walk through `v` is the edge `(w i).1` itself
  have key : ∀ j, (start src tgt (w j) = v ∨ finish src tgt (w j) = v) → (w j).1 = (w i).1 := by
    intro j hj
    have hjinc : src (w j).1 = v ∨ tgt (w j).1 = v := by
      rcases hj with hj | hj
      · rcases start_mem (src := src) (tgt := tgt) (w j) with h | h
        · exact Or.inl (h.symm.trans hj)
        · exact Or.inr (h.symm.trans hj)
      · rcases finish_mem (src := src) (tgt := tgt) (w j) with h | h
        · exact Or.inl (h.symm.trans hj)
        · exact Or.inr (h.symm.trans hj)
    have hjP : (w j).1 ∉ P := by
      intro hjP
      rcases hjinc with h | h
      · exact hvF (h ▸ (hP _ hjP).1)
      · exact hvF (h ▸ (hP _ hjP).2)
    have hle : idx (w j).1 ≤ idx (w i).1 := hmax j (by simp [hsdef, hjP])
    rcases lt_or_eq_of_le hle with hlt | heq
    · obtain ⟨h1, h2⟩ := hvfresh _ hjP hlt
      rcases hjinc with h | h
      · exact absurd h h1
      · exact absurd h h2
    · exact hidx _ _ hjP hiP heq
  rcases hwi : w i with ⟨e, b⟩
  rw [hwi] at hloop hv hvfresh hiP key
  simp only at hloop hv key
  rcases start_or_finish_eq (b := b) hv with hstart | hfin
  · -- the walk leaves `v` along `e`: look at the previous step
    have hprev : finish src tgt (w (i - 1)) = v := by
      rw [hchain, sub_add_cancel, hwi]
      exact hstart
    have he' : (w (i - 1)).1 = e := key (i - 1) (Or.inr hprev)
    rcases hw' : w (i - 1) with ⟨e', b'⟩
    rw [hw'] at hprev he'
    simp only at he'
    subst he'
    have hbb : b = !b' := eq_not_of_start_eq_finish hloop (hstart.trans hprev.symm)
    apply hnb (i - 1)
    rw [sub_add_cancel, hwi, hw', hbb]
    rfl
  · -- the walk enters `v` along `e`: look at the next step
    have hnext : start src tgt (w (i + 1)) = v := by
      rw [← hchain, hwi]
      exact hfin
    have he' : (w (i + 1)).1 = e := key (i + 1) (Or.inl hnext)
    rcases hw' : w (i + 1) with ⟨e', b'⟩
    rw [hw'] at hnext he'
    simp only at he'
    subst he'
    have hbb : b' = !b := eq_not_of_start_eq_finish hloop (hnext.trans hfin.symm)
    apply hnb i
    rw [hwi, hw', hbb]
    rfl

end Erdos910.Forest
