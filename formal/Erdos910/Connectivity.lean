/-
Erdős 910, paper "Connected Euclidean sets with a single nondegenerate connected type"
(Javilop/erdos-910-connected-sets, commit 4ab7513), Section 3, Lemma 3 (Connectivity).

We formalise the proof of Lemma 3 in an abstract setting.  The base `S` (a subtree of `T`,
as a topological space) and the vertical space `W` are arbitrary; the concrete facts about the
tree `T`, the space `W` and the graph test (3) that the proof uses are isolated as explicit
hypotheses:

* `IsCutPoint m` for markers (paper §2: "the two sides of each gluing are open after the
  marker is removed");
* `hpath` (paper §2: "two nonmarkers can be joined in `W` by a path meeting only finitely
  many markers");
* `hcutoff` (paper, proof of Lemma 3, necessity: the cut at two order-two points `a, b`
  and the three relatively closed pieces, with the middle graph dense by (3));
* `hsupply` (paper, proof of Lemma 3, sufficiency: every nonempty open part of `S` contains a
  nonempty compact clopen part `Q` of some `C_n`, on which the graph test (3) holds);
* `T5Space (S × W)` (paper: "compare distances to the two parts of a separation").

The density condition "the terminals of `E ∩ S` of height `m` are dense in `S`" is written
`Dense {x | f x = m}`; this is the same set because only true terminals have marker heights.
-/
import Mathlib

open Set Topology Filter

namespace Erdos910

section Connectivity

variable {S W : Type*} [TopologicalSpace S] [TopologicalSpace W]

/-- The graph `X_S = {(x, f x) : x ∈ S}`; the base `S` is a type. -/
def graphSet (f : S → W) : Set (S × W) := range fun x => (x, f x)

/-- `m` is a cut point: `W \ {m}` is the union of two disjoint nonempty open sides. -/
def IsCutPoint (m : W) : Prop :=
  ∃ A B : Set W, IsOpen A ∧ IsOpen B ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = {m}ᶜ

/-- The graph test (3) on a level piece `Q`: every compact set of nonmarker heights over a
set with nonempty interior meets the graph. -/
def GraphTest {Q : Type*} [TopologicalSpace Q] (f : Q → W) (M : Set W) : Prop :=
  ∀ K : Set (Q × W), IsCompact K → K ⊆ univ ×ˢ Mᶜ → (interior (Prod.fst '' K)).Nonempty →
    ∃ x, (x, f x) ∈ K

/-- Paper, Lemma 3 (necessity): "It meets both sides of each gluing and so contains every
marker."  A dense preconnected subset of `W` contains every cut point. -/
theorem IsCutPoint.mem_of_dense {m : W} (hm : IsCutPoint m) {Y : Set W}
    (hY : IsPreconnected Y) (hd : Dense Y) : m ∈ Y := by
  by_contra hmY
  obtain ⟨A, B, hA, hB, hAne, hBne, hAB, hcup⟩ := hm
  have hYAB : Y ⊆ A ∪ B := by
    intro y hy
    rw [hcup]
    rintro rfl
    exact hmY hy
  have h1 : (Y ∩ A).Nonempty := by
    simpa [inter_comm] using hd.inter_open_nonempty A hA hAne
  have h2 : (Y ∩ B).Nonempty := by
    simpa [inter_comm] using hd.inter_open_nonempty B hB hBne
  obtain ⟨z, -, hzA, hzB⟩ := hY A B hA hB hYAB h1 h2
  exact Set.disjoint_left.1 hAB hzA hzB

private lemma cwa_closed_piece {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {h : X → Y} {G F : Set X} (hF : IsClosed F) (hc : ContinuousOn h (G ∩ F)) {p : X}
    (hp : p ∈ G) : ContinuousWithinAt h (G ∩ F) p := by
  by_cases hpF : p ∈ F
  · exact hc p ⟨hp, hpF⟩
  · apply continuousWithinAt_of_notMem_closure
    intro hcl
    exact hpF ((hF.closure_subset_iff.2 inter_subset_right) hcl)

/-- Paper, Lemma 3 (necessity), the collapsing step: "Cut off the open direction at `a` away
from `b` and that at `b` away from `a`.  The middle region ... Its graph is a continuous image
of `X_S`. Collapse each removed direction to the graph point at its cut and keep the middle
fixed. This is continuous by pasting on three relatively closed sets."  If moreover the
heights over the middle region are dense (by (3) on `[a,b]`), every marker is a height over
the middle region. -/
theorem markers_mem_image_middle (f : S → W) {M : Set W}
    (hcut : ∀ m ∈ M, IsCutPoint m) (hG : IsPreconnected (graphSet f))
    {A₁ A₂ Mid : Set S} {a b : S}
    (h₁ : IsClosed A₁) (h₂ : IsClosed A₂) (hMid : IsClosed Mid)
    (hcover : A₁ ∪ Mid ∪ A₂ = univ) (h₁M : A₁ ∩ Mid ⊆ {a}) (h₂M : A₂ ∩ Mid ⊆ {b})
    (h₁₂ : Disjoint A₁ A₂) (ha : a ∈ Mid) (hb : b ∈ Mid)
    (hdense : Dense (f '' Mid)) : M ⊆ f '' Mid := by
  classical
  set G := graphSet f with hGdef
  let h : S × W → W := fun p => if p.1 ∈ A₁ then f a else if p.1 ∈ A₂ then f b else p.2
  -- on the middle piece of the graph, `h` is the height projection
  have hmid : ∀ x ∈ Mid, h (x, f x) = f x := by
    intro x hx
    by_cases hx1 : x ∈ A₁
    · have : x = a := h₁M ⟨hx1, hx⟩
      subst this
      simp [h, hx1]
    · by_cases hx2 : x ∈ A₂
      · have : x = b := h₂M ⟨hx2, hx⟩
        subst this
        simp [h, hx1, hx2]
      · simp [h, hx1, hx2]
  have hc1 : ContinuousOn h (G ∩ Prod.fst ⁻¹' A₁) := by
    refine (continuousOn_const (c := f a)).congr ?_
    rintro p ⟨-, hp⟩
    simp [h, show p.1 ∈ A₁ from hp]
  have hc2 : ContinuousOn h (G ∩ Prod.fst ⁻¹' A₂) := by
    refine (continuousOn_const (c := f b)).congr ?_
    rintro p ⟨-, hp⟩
    have hp1 : p.1 ∉ A₁ := fun h1 => Set.disjoint_left.1 h₁₂ h1 hp
    simp [h, hp1, show p.1 ∈ A₂ from hp]
  have hc0 : ContinuousOn h (G ∩ Prod.fst ⁻¹' Mid) := by
    refine continuous_snd.continuousOn.congr ?_
    rintro p ⟨⟨x, rfl⟩, hp⟩
    exact hmid x hp
  have hcont : ContinuousOn h G := by
    intro p hp
    have hcov : G ⊆ (G ∩ Prod.fst ⁻¹' A₁ ∪ G ∩ Prod.fst ⁻¹' Mid) ∪ G ∩ Prod.fst ⁻¹' A₂ := by
      intro q hq
      have : q.1 ∈ A₁ ∪ Mid ∪ A₂ := by rw [hcover]; trivial
      rcases this with (hq1 | hq0) | hq2
      · exact Or.inl (Or.inl ⟨hq, hq1⟩)
      · exact Or.inl (Or.inr ⟨hq, hq0⟩)
      · exact Or.inr ⟨hq, hq2⟩
    refine ContinuousWithinAt.mono ?_ hcov
    refine ContinuousWithinAt.union (ContinuousWithinAt.union ?_ ?_) ?_
    · exact cwa_closed_piece (h₁.preimage continuous_fst) hc1 hp
    · exact cwa_closed_piece (hMid.preimage continuous_fst) hc0 hp
    · exact cwa_closed_piece (h₂.preimage continuous_fst) hc2 hp
  have himage : h '' G = f '' Mid := by
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      by_cases hx1 : x ∈ A₁
      · exact ⟨a, ha, by simp [h, hx1]⟩
      · by_cases hx2 : x ∈ A₂
        · exact ⟨b, hb, by simp [h, hx1, hx2]⟩
        · have hx0 : x ∈ Mid := by
            have : x ∈ A₁ ∪ Mid ∪ A₂ := by rw [hcover]; trivial
            rcases this with (h' | h') | h'
            · exact absurd h' hx1
            · exact h'
            · exact absurd h' hx2
          exact ⟨x, hx0, (hmid x hx0).symm⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(x, f x), ⟨x, rfl⟩, hmid x hx⟩
  have hconn : IsPreconnected (f '' Mid) := by
    rw [← himage]
    exact hG.image h hcont
  intro m hm
  exact (hcut m hm).mem_of_dense hconn hdense

/-- The cut-off structure used in the necessity half of Lemma 3, inside an open set `O`. -/
def HasCutoff (f : S → W) (O : Set S) : Prop :=
  ∃ A₁ A₂ Mid : Set S, ∃ a b : S, IsClosed A₁ ∧ IsClosed A₂ ∧ IsClosed Mid ∧
    A₁ ∪ Mid ∪ A₂ = univ ∧ A₁ ∩ Mid ⊆ {a} ∧ A₂ ∩ Mid ⊆ {b} ∧ Disjoint A₁ A₂ ∧
    a ∈ Mid ∧ b ∈ Mid ∧ Mid ⊆ O ∧ Dense (f '' Mid)

/-- Paper, Lemma 3, necessity: if `X_S` is connected then `S` is connected and the points of
each marker height are dense in `S`. -/
theorem necessity (f : S → W) {M : Set W} (hcut : ∀ m ∈ M, IsCutPoint m)
    (hcutoff : ∀ O : Set S, IsOpen O → O.Nonempty → HasCutoff f O)
    (hG : IsPreconnected (graphSet f)) :
    PreconnectedSpace S ∧ ∀ m ∈ M, Dense {x | f x = m} := by
  refine ⟨⟨?_⟩, ?_⟩
  · have : Prod.fst '' graphSet f = univ := by
      apply eq_univ_of_forall
      intro x
      exact ⟨(x, f x), ⟨x, rfl⟩, rfl⟩
    rw [← this]
    exact hG.image _ continuous_fst.continuousOn
  · intro m hm
    rw [dense_iff_inter_open]
    intro O hO hne
    obtain ⟨A₁, A₂, Mid, a, b, h₁, h₂, h₀, hcov, h₁M, h₂M, h₁₂, ha, hb, hMO, hd⟩ :=
      hcutoff O hO hne
    obtain ⟨x, hx, hfx⟩ :=
      markers_mem_image_middle f hcut hG h₁ h₂ h₀ hcov h₁M h₂M h₁₂ ha hb hd hm
    exact ⟨x, hMO hx, hfx⟩

/-- Paper, Lemma 3, sufficiency, the Baire step on a compact piece `Q`: "For each of them
`(Q × F) \ (U ∪ V)` is compact, and its projection is nowhere dense in `Q` by (3) ... By
Baire's theorem some `x ∈ Q` avoids all these projections. The entire path at `x` is then
covered by `U, V`, contrary to its connectedness." -/
theorem baire_fibre_contradiction {Q : Type*} [TopologicalSpace Q] [CompactSpace Q]
    [T2Space Q] [Nonempty Q] (f : Q → W) {M : Set W} (htest : GraphTest f M)
    {U V : Set (Q × W)} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hgraph : ∀ x, (x, f x) ∈ U ∪ V)
    {Γ : Set W} (hΓ : IsPreconnected Γ) {u w : W} (hu : u ∈ Γ) (hw : w ∈ Γ)
    (hQu : ∀ x, (x, u) ∈ U) (hQw : ∀ x, (x, w) ∈ V)
    (F : ℕ → Set W) (hF : ∀ n, IsCompact (F n)) (hFM : ∀ n, Disjoint (F n) M)
    (hcov : Γ \ M ⊆ ⋃ n, F n)
    (hmark : ∀ x, ∀ m ∈ Γ ∩ M, (x, m) ∈ U ∪ V) : False := by
  set K : ℕ → Set (Q × W) := fun n => (univ ×ˢ F n) \ (U ∪ V) with hKdef
  have hKc : ∀ n, IsCompact (K n) := fun n =>
    (isCompact_univ.prod (hF n)).diff (hU.union hV)
  have hKM : ∀ n, K n ⊆ univ ×ˢ Mᶜ := by
    rintro n ⟨x, y⟩ ⟨⟨-, hy⟩, -⟩
    exact ⟨trivial, fun hyM => Set.disjoint_left.1 (hFM n) hy hyM⟩
  have hclosed : ∀ n, IsClosed (Prod.fst '' K n) := fun n =>
    ((hKc n).image continuous_fst).isClosed
  have hKint : ∀ n, IsNowhereDense (Prod.fst '' K n) := by
    intro n
    rw [(hclosed n).isNowhereDense_iff]
    by_contra hne
    obtain ⟨x, hx⟩ := htest (K n) (hKc n) (hKM n) (nonempty_iff_ne_empty.2 hne)
    exact hx.2 (hgraph x)
  have hint : interior (⋃ n, Prod.fst '' K n) = ∅ := interior_iUnion_of_isClosed hclosed hKint
  obtain ⟨x, hx⟩ : ∃ x, x ∉ ⋃ n, Prod.fst '' K n := by
    by_contra hall
    push Not at hall
    have : (⋃ n, Prod.fst '' K n) = univ := eq_univ_of_forall hall
    rw [this, interior_univ] at hint
    exact (univ_nonempty : (univ : Set Q).Nonempty).ne_empty hint
  have hfib : ∀ y ∈ Γ, (x, y) ∈ U ∪ V := by
    intro y hy
    by_cases hyM : y ∈ M
    · exact hmark x y ⟨hy, hyM⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov ⟨hy, hyM⟩)
      by_contra hxy
      exact hx (mem_iUnion.2 ⟨n, ⟨(x, y), ⟨⟨trivial, hn⟩, hxy⟩, rfl⟩⟩)
  have hsl : Continuous fun y : W => (x, y) := by fun_prop
  obtain ⟨y, -, hyU, hyV⟩ := hΓ _ _ (hU.preimage hsl) (hV.preimage hsl) hfib
    ⟨u, hu, hQu x⟩ ⟨w, hw, hQw x⟩
  exact Set.disjoint_left.1 hUV hyU hyV

/-- Paper, Lemma 3, sufficiency: "For each such marker `m` in turn, choose a terminal of
height `m` in the current open set and shrink that set to a nonempty relatively open subset
over which the constant height `m` lies in `U ∪ V` ... just finitely many shrinkings." -/
theorem shrink_for_markers (f : S → W) {U V : Set (S × W)} (hU : IsOpen U) (hV : IsOpen V)
    (hgraph : ∀ x, (x, f x) ∈ U ∪ V) (ms : Finset W)
    (hdense : ∀ m ∈ ms, Dense {x | f x = m})
    {O : Set S} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ O' ⊆ O, IsOpen O' ∧ O'.Nonempty ∧ ∀ m ∈ ms, ∀ x ∈ O', (x, m) ∈ U ∪ V := by
  classical
  induction ms using Finset.induction_on generalizing O with
  | empty => exact ⟨O, subset_rfl, hO, hne, by simp⟩
  | insert m ms _ ih =>
    obtain ⟨x, hxO, hfx⟩ :=
      (hdense m (Finset.mem_insert_self _ _)).inter_open_nonempty O hO hne
    set A : Set S := {y | (y, m) ∈ U ∪ V} with hAdef
    have hA : IsOpen A := (hU.union hV).preimage (by fun_prop)
    have hxA : x ∈ A := by
      simp only [hAdef, mem_ofPred_eq]
      have hfx' : f x = m := hfx
      rw [← hfx']
      exact hgraph x
    obtain ⟨O', hO'sub, hO'o, hO'ne, hO'⟩ :=
      ih (fun m' hm' => hdense m' (Finset.mem_insert_of_mem hm')) (hO.inter hA) ⟨x, hxO, hxA⟩
    refine ⟨O', hO'sub.trans inter_subset_left, hO'o, hO'ne, ?_⟩
    intro m' hm' y hy
    rcases Finset.mem_insert.1 hm' with rfl | hm'
    · exact (hO'sub hy).2
    · exact hO' m' hm' y hy

/-- Paper, Lemma 3, sufficiency: "Cover the nonmarker part of the path by countably many
compact subpaths `F` missing `M`."  For a path meeting only finitely many markers. -/
theorem path_nonmarkers_sigma_compact [T1Space W] {u w : W} (γ : Path u w) {M : Set W}
    (hfin : (range γ ∩ M).Finite) :
    ∃ F : ℕ → Set W, (∀ n, IsCompact (F n)) ∧ (∀ n, Disjoint (F n) M) ∧
      range γ \ M ⊆ ⋃ n, F n := by
  have hP : IsClosed (γ ⁻¹' (range γ ∩ M)) := hfin.isClosed.preimage γ.continuous
  obtain ⟨g, hgo, hgeq⟩ := isGδ_iff_eq_iInter_nat.1 hP.isGδ
  refine ⟨fun n => γ '' (g n)ᶜ, fun n => ((hgo n).isClosed_compl.isCompact).image γ.continuous,
    ?_, ?_⟩
  · intro n
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ hM
    have : t ∈ γ ⁻¹' (range γ ∩ M) := ⟨⟨t, rfl⟩, hM⟩
    rw [hgeq] at this
    exact ht (mem_iInter.1 this n)
  · rintro _ ⟨⟨t, rfl⟩, hM⟩
    have : t ∉ γ ⁻¹' (range γ ∩ M) := fun h => hM h.2
    rw [hgeq, mem_iInter] at this
    push Not at this
    obtain ⟨n, hn⟩ := this
    exact mem_iUnion.2 ⟨n, ⟨t, hn, rfl⟩⟩

/-- Paper, Lemma 3, sufficiency: if `S` is connected and the points of each marker height
are dense in `S`, then `X_S` is connected. -/
theorem sufficiency [T1Space W] [T2Space S] [T5Space (S × W)] (f : S → W) {M : Set W}
    (hnm : Dense Mᶜ)
    (hpath : ∀ u w : W, u ∉ M → w ∉ M → ∃ γ : Path u w, (range γ ∩ M).Finite)
    (hsupply : ∀ O : Set S, IsOpen O → O.Nonempty →
      ∃ Q ⊆ O, IsCompact Q ∧ Q.Nonempty ∧ GraphTest (fun x : Q => f x) M)
    [PreconnectedSpace S] (hdense : ∀ m ∈ M, Dense {x | f x = m}) :
    IsPreconnected (graphSet f) := by
  classical
  intro u v hu hv hGuv hGu hGv
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  -- Step 0: disjoint open sets `U, V` (paper: "compare distances to the two parts").
  set G := graphSet f
  have hsep1 : Disjoint (closure (G ∩ u)) (G ∩ v) := by
    rw [Set.disjoint_left]
    intro p hp hpv
    have hdisj : Disjoint v (G ∩ u) := by
      rw [Set.disjoint_left]
      intro q hqv hqu
      have : q ∈ G ∩ (u ∩ v) := ⟨hqu.1, hqu.2, hqv⟩
      rw [hempty] at this
      exact this
    exact (hdisj.closure_right hv).ne_of_mem hpv.2 hp rfl
  have hsep2 : Disjoint (G ∩ u) (closure (G ∩ v)) := by
    rw [Set.disjoint_right]
    intro p hp hpu
    have hdisj : Disjoint u (G ∩ v) := by
      rw [Set.disjoint_left]
      intro q hqu hqv
      have : q ∈ G ∩ (u ∩ v) := ⟨hqv.1, hqu, hqv.2⟩
      rw [hempty] at this
      exact this
    exact (hdisj.closure_right hu).ne_of_mem hpu.2 hp rfl
  obtain ⟨U, V, hU, hV, hGU, hGV, hUV⟩ :=
    separatedNhds_iff_disjoint.2 (completely_normal hsep1 hsep2)
  have hgraph : ∀ x, (x, f x) ∈ U ∪ V := by
    intro x
    have hx : (x, f x) ∈ G := ⟨x, rfl⟩
    rcases hGuv hx with h | h
    · exact Or.inl (hGU ⟨hx, h⟩)
    · exact Or.inr (hGV ⟨hx, h⟩)
  -- Step 1: the projections overlap.
  have hUo : IsOpen (Prod.fst '' U) := isOpenMap_fst U hU
  have hVo : IsOpen (Prod.fst '' V) := isOpenMap_fst V hV
  have hcovS : (univ : Set S) ⊆ Prod.fst '' U ∪ Prod.fst '' V := by
    intro x _
    rcases hgraph x with h | h
    · exact Or.inl ⟨_, h, rfl⟩
    · exact Or.inr ⟨_, h, rfl⟩
  obtain ⟨p, hpG, hpu⟩ := hGu
  obtain ⟨q, hqG, hqv⟩ := hGv
  obtain ⟨x₀, -, ⟨⟨_, y₁⟩, hy₁, rfl⟩, ⟨⟨x₀', y₂⟩, hy₂, hx₀'⟩⟩ :=
    isPreconnected_univ _ _ hUo hVo hcovS ⟨p.1, trivial, ⟨p, hGU ⟨hpG, hpu⟩, rfl⟩⟩
      ⟨q.1, trivial, ⟨q, hGV ⟨hqG, hqv⟩, rfl⟩⟩
  simp only at hx₀'
  subst hx₀'
  obtain ⟨O₁, N₁, hO₁, hN₁, hxO₁, hyN₁, hsub₁⟩ := isOpen_prod_iff.1 hU _ _ hy₁
  obtain ⟨O₂, N₂, hO₂, hN₂, hxO₂, hyN₂, hsub₂⟩ := isOpen_prod_iff.1 hV _ _ hy₂
  obtain ⟨u', hu'N, hu'M⟩ := hnm.inter_open_nonempty N₁ hN₁ ⟨_, hyN₁⟩
  obtain ⟨w', hw'N, hw'M⟩ := hnm.inter_open_nonempty N₂ hN₂ ⟨_, hyN₂⟩
  -- Step 2: a path between the nonmarkers `u'`, `w'` meeting finitely many markers.
  obtain ⟨γ, hγ⟩ := hpath u' w' hu'M hw'M
  obtain ⟨F, hFc, hFM, hFcov⟩ := path_nonmarkers_sigma_compact γ hγ
  -- Step 3: shrink for the finitely many markers on the path.
  obtain ⟨O₃, hO₃sub, hO₃, hO₃ne, hO₃mk⟩ :=
    shrink_for_markers f hU hV hgraph hγ.toFinset (fun m hm => hdense m
      ((Set.Finite.mem_toFinset hγ).1 hm).2) (hO₁.inter hO₂) ⟨_, hxO₁, hxO₂⟩
  -- Step 4: a compact piece of a Cantor level on which the graph test holds.
  obtain ⟨Q, hQO, hQc, hQne, htest⟩ := hsupply O₃ hO₃ hO₃ne
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQc
  have : Nonempty Q := hQne.to_subtype
  have hinc : Continuous fun r : Q × W => ((r.1 : S), r.2) := by fun_prop
  refine baire_fibre_contradiction (fun x : Q => f x) htest (hU.preimage hinc)
    (hV.preimage hinc) ?_ (fun x => hgraph x) (isPreconnected_range γ.continuous)
    (u := u') (w := w') ⟨0, γ.source⟩ ⟨1, γ.target⟩ ?_ ?_ F hFc hFM hFcov ?_
  · rw [Set.disjoint_left]
    intro r hrU hrV
    exact Set.disjoint_left.1 hUV hrU hrV
  · intro x
    exact hsub₁ ⟨(hO₃sub (hQO x.2)).1, hu'N⟩
  · intro x
    exact hsub₂ ⟨(hO₃sub (hQO x.2)).2, hw'N⟩
  · intro x m hm
    exact hO₃mk m ((Set.Finite.mem_toFinset hγ).2 hm) x (hQO x.2)

/-- **Lemma 3 (Connectivity), abstract form.**  Under the structural hypotheses isolated from
the paper, `X_S` is connected iff `S` is connected and, for each marker `m`, the points of
height `m` (the true terminals of height `m`) are dense in `S`. -/
theorem connectivity_iff [T1Space W] [T2Space S] [T5Space (S × W)] (f : S → W) {M : Set W}
    (hcut : ∀ m ∈ M, IsCutPoint m) (hnm : Dense Mᶜ)
    (hpath : ∀ u w : W, u ∉ M → w ∉ M → ∃ γ : Path u w, (range γ ∩ M).Finite)
    (hcutoff : ∀ O : Set S, IsOpen O → O.Nonempty → HasCutoff f O)
    (hsupply : ∀ O : Set S, IsOpen O → O.Nonempty →
      ∃ Q ⊆ O, IsCompact Q ∧ Q.Nonempty ∧ GraphTest (fun x : Q => f x) M) :
    IsPreconnected (graphSet f) ↔ PreconnectedSpace S ∧ ∀ m ∈ M, Dense {x | f x = m} := by
  constructor
  · exact necessity f hcut hcutoff
  · rintro ⟨hS, hd⟩
    exact sufficiency f hnm hpath hsupply hd

end Connectivity

end Erdos910
