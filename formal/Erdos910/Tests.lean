/-
Erdős 910 paper (Javilop/erdos-910-connected-sets, commit 4ab7513), Section 2, "Testing
convergence", used throughout Sections 5-7:

* the tests `d_i(y) = min{1, dist(y, a_i)}` for a dense sequence `a_i`;
* the metric `D(g,h) = ∑ 2^{-i} sup_y |d_i(g y) - d_i(h y)|` on maps of `W`;
* the comparison (1) "(∀ i, |d_i(u_n) - d_i(w_n)| → 0) ⟹ (u_n → z ⟺ w_n → z)";
* "`D(g_n,h_n) → 0` permits replacing `g_n y_n` by `h_n y_n` in convergence tests";
* matching (2) "`y_n → u ⟺ H_n y_n → w`", and "the same holds if the indices are replaced by
  any sequence tending to infinity";
* the estimate (6) of Section 7, `|d_j(z') - d_j(g z)| ≤ 2^{j+1} δ`.

Indexing: our `a i` (`i : ℕ`) is the paper's `a_{i+1}`, with weight `(1/2)^(i+1)`.
`W` is any metric space (the paper's `W` is a separable metric space).
-/
import Mathlib

open Filter Topology Set

namespace Erdos910.Tests

variable {W : Type*} [MetricSpace W]

/-- The test functions `d_i(y) = min{1, dist(y, a_i)}`. -/
noncomputable def d (a : ℕ → W) (i : ℕ) (y : W) : ℝ := min 1 (dist y (a i))

lemma d_nonneg (a : ℕ → W) (i : ℕ) (y : W) : 0 ≤ d a i y :=
  le_min zero_le_one dist_nonneg

lemma d_le_one (a : ℕ → W) (i : ℕ) (y : W) : d a i y ≤ 1 := min_le_left _ _

lemma abs_d_sub_le_one (a : ℕ → W) (i : ℕ) (y y' : W) : |d a i y - d a i y'| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [d_nonneg a i y, d_nonneg a i y', d_le_one a i y, d_le_one a i y']

/-- One direction of the comparison (1). -/
theorem tendsto_of_tests (a : ℕ → W) (ha : DenseRange a) {u w : ℕ → W} (z : W)
    (h : ∀ i, Tendsto (fun n => |d a i (u n) - d a i (w n)|) atTop (𝓝 0))
    (hu : Tendsto u atTop (𝓝 z)) : Tendsto w atTop (𝓝 z) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  set δ := min ε 1 / 4 with hδdef
  have hδ : 0 < δ := by positivity
  have hmin1 : min ε 1 ≤ 1 := min_le_right _ _
  have hminε : min ε 1 ≤ ε := min_le_left _ _
  obtain ⟨i, hi⟩ := ha.exists_dist_lt z hδ
  obtain ⟨N₁, hN₁⟩ := hu δ hδ
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 (h i) δ hδ
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have h1 := hN₁ n (le_of_max_le_left hn)
  have h2 := hN₂ n (le_of_max_le_right hn)
  rw [Real.dist_eq, sub_zero, abs_abs] at h2
  have hu_ai : dist (u n) (a i) < 2 * δ := by
    calc dist (u n) (a i) ≤ dist (u n) z + dist z (a i) := dist_triangle _ _ _
      _ < δ + δ := add_lt_add h1 hi
      _ = 2 * δ := by ring
  have hdu : d a i (u n) < 2 * δ := lt_of_le_of_lt (min_le_right _ _) hu_ai
  have hdw : d a i (w n) < 3 * δ := by
    have := abs_lt.1 h2
    linarith [this.1, this.2]
  have hw_ai : dist (w n) (a i) < 3 * δ := by
    unfold d at hdw
    rcases le_total 1 (dist (w n) (a i)) with hle | hle
    · rw [min_eq_left hle] at hdw; linarith
    · rw [min_eq_right hle] at hdw; exact hdw
  calc dist (w n) z ≤ dist (w n) (a i) + dist (a i) z := dist_triangle _ _ _
    _ < 3 * δ + δ := add_lt_add hw_ai (by rw [dist_comm]; exact hi)
    _ = 4 * δ := by ring
    _ ≤ ε := by linarith

/-- **The comparison (1).** -/
theorem tendsto_iff_of_tests (a : ℕ → W) (ha : DenseRange a) {u w : ℕ → W} (z : W)
    (h : ∀ i, Tendsto (fun n => |d a i (u n) - d a i (w n)|) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 z) ↔ Tendsto w atTop (𝓝 z) := by
  refine ⟨tendsto_of_tests a ha z h, tendsto_of_tests a ha z fun i => ?_⟩
  simpa [abs_sub_comm] using h i

/-- The `i`-th uniform test distance `sup_y |d_i(g y) - d_i(h y)|`. -/
noncomputable def supTest (a : ℕ → W) (i : ℕ) (g h : W → W) : ℝ :=
  ⨆ y, |d a i (g y) - d a i (h y)|

lemma supTest_nonneg (a : ℕ → W) (i : ℕ) (g h : W → W) : 0 ≤ supTest a i g h :=
  Real.iSup_nonneg fun _ => abs_nonneg _

lemma supTest_le_one (a : ℕ → W) (i : ℕ) (g h : W → W) : supTest a i g h ≤ 1 :=
  Real.iSup_le (fun _ => abs_d_sub_le_one a i _ _) zero_le_one

lemma le_supTest (a : ℕ → W) (i : ℕ) (g h : W → W) (y : W) :
    |d a i (g y) - d a i (h y)| ≤ supTest a i g h :=
  le_ciSup (f := fun y => |d a i (g y) - d a i (h y)|)
    ⟨1, by rintro _ ⟨y, rfl⟩; exact abs_d_sub_le_one a i _ _⟩ y

/-- The metric `D(g,h) = ∑ 2^{-i} sup_y |d_i(g y) - d_i(h y)|` on maps of `W`. -/
noncomputable def D (a : ℕ → W) (g h : W → W) : ℝ :=
  ∑' i, (1 / 2 : ℝ) ^ (i + 1) * supTest a i g h

lemma summable_D (a : ℕ → W) (g h : W → W) :
    Summable fun i => (1 / 2 : ℝ) ^ (i + 1) * supTest a i g h := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (by positivity) (supTest_nonneg a i g h))
    (fun i => ?_) (summable_geometric_two.mul_left (1 / 2))
  calc (1 / 2 : ℝ) ^ (i + 1) * supTest a i g h ≤ (1 / 2 : ℝ) ^ (i + 1) * 1 :=
        mul_le_mul_of_nonneg_left (supTest_le_one a i g h) (by positivity)
    _ = 1 / 2 * (1 / 2) ^ i := by ring

lemma D_nonneg (a : ℕ → W) (g h : W → W) : 0 ≤ D a g h :=
  tsum_nonneg fun i => mul_nonneg (by positivity) (supTest_nonneg a i g h)

lemma D_comm (a : ℕ → W) (g h : W → W) : D a g h = D a h g := by
  unfold D supTest
  simp_rw [abs_sub_comm]

lemma D_triangle (a : ℕ → W) (g h k : W → W) : D a g k ≤ D a g h + D a h k := by
  unfold D
  rw [← (summable_D a g h).tsum_add (summable_D a h k)]
  refine (summable_D a g k).tsum_le_tsum (fun i => ?_)
    ((summable_D a g h).add (summable_D a h k))
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Real.iSup_le (fun y => ?_)
    (add_nonneg (supTest_nonneg a i g h) (supTest_nonneg a i h k))
  calc |d a i (g y) - d a i (k y)|
      ≤ |d a i (g y) - d a i (h y)| + |d a i (h y) - d a i (k y)| := abs_sub_le _ _ _
    _ ≤ supTest a i g h + supTest a i h k := add_le_add (le_supTest a i g h y) (le_supTest a i h k y)

/-- A single test is controlled by `D`: `|d_i(g y) - d_i(h y)| ≤ 2^i D(g,h)` (paper indexing). -/
theorem abs_d_sub_le_D (a : ℕ → W) (i : ℕ) (g h : W → W) (y : W) :
    |d a i (g y) - d a i (h y)| ≤ 2 ^ (i + 1) * D a g h := by
  have h1 : (1 / 2 : ℝ) ^ (i + 1) * supTest a i g h ≤ D a g h :=
    (summable_D a g h).le_tsum i fun j _ => mul_nonneg (by positivity) (supTest_nonneg a j g h)
  have h2 : (2 : ℝ) ^ (i + 1) * (1 / 2) ^ (i + 1) = 1 := by
    rw [← mul_pow]; norm_num
  calc |d a i (g y) - d a i (h y)| ≤ supTest a i g h := le_supTest a i g h y
    _ = 2 ^ (i + 1) * ((1 / 2) ^ (i + 1) * supTest a i g h) := by rw [← mul_assoc, h2, one_mul]
    _ ≤ 2 ^ (i + 1) * D a g h := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- "It is a metric since the tests `d_i` separate points." -/
theorem eq_of_D_eq_zero (a : ℕ → W) (ha : DenseRange a) {g h : W → W} (hD : D a g h = 0) :
    g = h := by
  funext y
  by_contra hne
  set p := g y
  set q := h y
  have hpq : 0 < dist p q := dist_pos.2 hne
  set r := min 1 (dist p q) / 3 with hrdef
  have hr : 0 < r := by positivity
  obtain ⟨i, hi⟩ := ha.exists_dist_lt p hr
  have hzero : |d a i p - d a i q| = 0 := by
    have := abs_d_sub_le_D a i g h y
    rw [hD, mul_zero] at this
    exact le_antisymm this (abs_nonneg _)
  have hdp : d a i p < r := lt_of_le_of_lt (min_le_right _ _) (by rw [dist_comm] at hi ⊢; exact hi)
  have h3r : 3 * r ≤ dist p q := by
    have : min 1 (dist p q) ≤ dist p q := min_le_right _ _
    linarith
  have h3r1 : 3 * r ≤ 1 := by
    have : min 1 (dist p q) ≤ 1 := min_le_left _ _
    linarith
  have hdq : 2 * r ≤ d a i q := by
    unfold d
    refine le_min (by linarith) ?_
    have := dist_triangle p (a i) q
    rw [dist_comm (a i) q] at this
    have hpi : dist p (a i) < r := hi
    linarith
  rw [abs_eq_zero, sub_eq_zero] at hzero
  linarith

/-- "In particular `D(g_n,h_n) → 0` permits replacing `g_n y_n` by `h_n y_n` in convergence
tests with arbitrary varying inputs `y_n`." -/
theorem tendsto_iff_of_D_tendsto_zero (a : ℕ → W) (ha : DenseRange a) {g h : ℕ → W → W}
    (hD : Tendsto (fun n => D a (g n) (h n)) atTop (𝓝 0)) (y : ℕ → W) (z : W) :
    Tendsto (fun n => g n (y n)) atTop (𝓝 z) ↔ Tendsto (fun n => h n (y n)) atTop (𝓝 z) := by
  refine tendsto_iff_of_tests a ha z fun i => ?_
  have hbound : Tendsto (fun n => 2 ^ (i + 1) * D a (g n) (h n)) atTop (𝓝 0) := by
    simpa using hD.const_mul ((2 : ℝ) ^ (i + 1))
  exact squeeze_zero (fun n => abs_nonneg _) (fun n => abs_d_sub_le_D a i (g n) (h n) (y n))
    hbound

/-- Section 7, estimate (6): if `g'` and `g` lie in a common `D`-ball of radius `δ` and
`z' = g' z`, then `|d_j(z') - d_j(g z)| ≤ 2^{j+1}·2δ` in our indexing (paper: `2^{j+1} δ`
with weight `2^{-j}`). -/
theorem finaltest (a : ℕ → W) (j : ℕ) {g g' c : W → W} {δ : ℝ}
    (hg : D a g c < δ) (hg' : D a g' c < δ) (z : W) :
    |d a j (g' z) - d a j (g z)| ≤ 2 ^ (j + 1) * (2 * δ) := by
  have hD : D a g' g ≤ 2 * δ := by
    have := D_triangle a g' c g
    rw [D_comm a c g] at this
    linarith
  exact (abs_d_sub_le_D a j g' g z).trans (mul_le_mul_of_nonneg_left hD (by positivity))

section Matching

/-- A sequence of maps `H_n` *matches* `u` to `w` (paper (2)). -/
def Matches (H : ℕ → W → W) (u w : W) : Prop :=
  ∀ y : ℕ → W, Tendsto y atTop (𝓝 u) ↔ Tendsto (fun n => H n (y n)) atTop (𝓝 w)

private lemma eventually_index_large (m : ℕ → ℕ) (J : ℕ) :
    ∃ V, ∀ j, V ≤ m j → J ≤ j := by
  refine ⟨(Finset.range J).sup m + 1, fun j hj => ?_⟩
  by_contra hjJ
  push Not at hjJ
  have : m j ≤ (Finset.range J).sup m := Finset.le_sup (Finset.mem_range.2 hjJ)
  omega

/-- Merging a subsequence into a default sequence along the values of `m`. -/
private noncomputable def merge {X : Type*} (m : ℕ → ℕ) (z d : ℕ → X) (v : ℕ) : X := by
  classical
  exact if hv : ∃ j, m j = v then z (Classical.choose hv) else d v

private lemma merge_tendsto {X Y : Type*} (m : ℕ → ℕ) (z d : ℕ → X) (F : ℕ → X → Y)
    {l : Filter Y} (hz : Tendsto (fun j => F (m j) (z j)) atTop l)
    (hd : Tendsto (fun v => F v (d v)) atTop l) :
    Tendsto (fun v => F v (merge m z d v)) atTop l := by
  classical
  intro S hS
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hz hS)
  obtain ⟨V₁, hV₁⟩ := eventually_atTop.1 (hd hS)
  obtain ⟨V₀, hV₀⟩ := eventually_index_large m J
  refine eventually_atTop.2 ⟨max V₀ V₁, fun v hv => ?_⟩
  show F v (merge m z d v) ∈ S
  unfold merge
  split_ifs with hex
  · have hspec := Classical.choose_spec hex
    have hJle : J ≤ Classical.choose hex := by
      apply hV₀
      rw [hspec]
      exact le_of_max_le_left hv
    have : F (m (Classical.choose hex)) (z (Classical.choose hex)) ∈ S := hJ _ hJle
    rw [hspec] at this
    exact this
  · exact hV₁ v (le_of_max_le_right hv)

private lemma merge_frequently {X : Type*} (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (z d : ℕ → X) (Q : ℕ → X → Prop) (hz : ∀ j, Q (m j) (z j)) :
    ∃ᶠ v in atTop, Q v (merge m z d v) := by
  classical
  rw [frequently_atTop]
  intro V
  obtain ⟨j, hj⟩ := (eventually_atTop.1 (hm.eventually_ge_atTop V))
  refine ⟨m j, hj j le_rfl, ?_⟩
  have hex : ∃ j', m j' = m j := ⟨j, rfl⟩
  unfold merge
  rw [dite_eq_left hex]
  have := hz (Classical.choose hex)
  rwa [Classical.choose_spec hex] at this

/-- "The same holds if the indices are replaced by any sequence tending to infinity."  Here
`hpre` provides the points `H_n^{-1} w` used in the paper's proof. -/
theorem Matches.comp {H : ℕ → W → W} {u w : W} (hH : Matches H u w)
    (hpre : ∀ n, ∃ y, H n y = w) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Matches (fun n => H (k n)) u w := by
  intro y
  constructor
  · intro hy
    by_contra hnot
    obtain ⟨N, hN, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.1 hnot
    obtain ⟨φ, hφ, hPφ⟩ := extraction_of_frequently_atTop hfreq
    have hm : Tendsto (k ∘ φ) atTop atTop := hk.comp hφ.tendsto_atTop
    set y' := merge (k ∘ φ) (y ∘ φ) (fun _ => u)
    have hy' : Tendsto y' atTop (𝓝 u) :=
      merge_tendsto (k ∘ φ) (y ∘ φ) (fun _ => u) (fun _ x => x) (hy.comp hφ.tendsto_atTop)
        tendsto_const_nhds
    have hconv := (hH y').1 hy'
    have hfr := merge_frequently (k ∘ φ) hm (y ∘ φ) (fun _ => u)
      (fun v x => H v x ∉ N) hPφ
    obtain ⟨v, hv1, hv2⟩ := (hfr.and_eventually (hconv hN)).exists
    exact hv1 hv2
  · intro hHy
    by_contra hnot
    obtain ⟨N, hN, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.1 hnot
    obtain ⟨φ, hφ, hPφ⟩ := extraction_of_frequently_atTop hfreq
    have hm : Tendsto (k ∘ φ) atTop atTop := hk.comp hφ.tendsto_atTop
    choose pre hpre' using hpre
    set y' := merge (k ∘ φ) (y ∘ φ) pre
    have hHy' : Tendsto (fun v => H v (y' v)) atTop (𝓝 w) := by
      refine merge_tendsto (k ∘ φ) (y ∘ φ) pre H (hHy.comp hφ.tendsto_atTop) ?_
      simp only [hpre']
      exact tendsto_const_nhds
    have hconv := (hH y').2 hHy'
    have hfr := merge_frequently (k ∘ φ) hm (y ∘ φ) pre (fun _ x => x ∉ N) hPφ
    obtain ⟨v, hv1, hv2⟩ := (hfr.and_eventually (hconv hN)).exists
    exact hv1 hv2

/-- Lemma 7, proof ("This proves (input) everywhere required"): "On approach to an end of a
piece the motions are at `D`-distance tending to zero from terms of its endpoint sequence with
indices tending to infinity. ... By (1) we may replace the motions by those terms, and then
apply (2)."  This is (5) up to the ends. -/
theorem Matches.of_D_close {a : ℕ → W} (ha : DenseRange a) {H : ℕ → W → W} {u w : W}
    (hH : Matches H u w) (hpre : ∀ n, ∃ y, H n y = w) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop) {g : ℕ → W → W}
    (hD : Tendsto (fun n => D a (g n) (H (k n))) atTop (𝓝 0)) : Matches g u w := by
  intro y
  rw [tendsto_iff_of_D_tendsto_zero a ha hD y w]
  exact hH.comp hpre hk y

end Matching

end Erdos910.Tests
