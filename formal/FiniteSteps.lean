import Mathlib

/-!
# Erdős #910: finite and algebraic steps of Sections 4–7

This file accompanies the verification guide for the paper
"Connected Euclidean sets with a single nondegenerate connected type".
It proves the finite, order-theoretic and algebraic steps that the written
proof of Lemmas 5–7 and of the assembly in Section 7 relies on.
The topology, the transfinite labelling and the assembly itself are
written arguments; the guide says which theorem below is used where.

* §1  Lemma 5(c): a closed walk without immediate backtracking uses only
      prescribed arrows, if every other arrow had a fresh end when added.
* §2  The separation step in the proof of Lemma 6 (loops on `Z`).
* §3  Motions: commutation, stabilization of chains, retention of tests
      for the fields and for their inverses (Lemma 6, "Limits of motions").
* §4  The test metric: tails and single tests (§6 threshold, display (11)).
* §5  Metric bookkeeping in Lemma 7 and in the balls of Section 7.
* §6  "These tests suffice" in Lemma 5 (first repeated position).
* §7  Selection by one nonprincipal ultrafilter (Lemma 6).
* §8  Exhaustion of terminals (Section 7).
* §9  Monotone maps close on a fine mesh stay uniformly close (Lemma 5).
-/

namespace Erdos910Steps

open Function

/-! ## 1. Lemma 5(c) -/

/-- Arrows of the level graph. `free t` is the `t`-th unprescribed regular
arrow in order of addition; `pres q` is a prescribed arrow. -/
inductive Edge (N : ℕ) (P : Type) where
  | free : Fin N → Edge N P
  | pres : P → Edge N P
  deriving DecidableEq

/-- Endpoints. For `free t` the input end is `p t` and the output end is the
end `c t` that was fresh when the arrow was added. For `pres q` both ends
lie in the finite set `F`. -/
structure Arrows (V P : Type) (N : ℕ) where
  p : Fin N → V
  c : Fin N → V
  pa : P → V
  pb : P → V
  F : Set V

variable {V P : Type} {N : ℕ}

def Arrows.tail (A : Arrows V P N) : Edge N P → V
  | .free t => A.p t
  | .pres q => A.pa q

def Arrows.head (A : Arrows V P N) : Edge N P → V
  | .free t => A.c t
  | .pres q => A.pb q

/-- Source of an arrow traversed forwards (`rev = false`) or backwards. -/
def Arrows.src (A : Arrows V P N) (e : Edge N P) (rev : Bool) : V :=
  if rev then A.head e else A.tail e

/-- Target of an arrow traversed forwards (`rev = false`) or backwards. -/
def Arrows.tgt (A : Arrows V P N) (e : Edge N P) (rev : Bool) : V :=
  if rev then A.tail e else A.head e

/-- The freshness rule of Lemma 5: when the `t`-th unprescribed arrow is
added, its end `c t` lies outside `F`, differs from its other end, and is not
an end of any earlier unprescribed arrow. -/
def Arrows.Fresh (A : Arrows V P N) : Prop :=
  ∀ t, A.c t ∉ A.F ∧ A.c t ≠ A.p t ∧ ∀ s < t, A.c t ≠ A.p s ∧ A.c t ≠ A.c s

/-- **Lemma 5(c).** Let the prescribed arrows join vertices of `F` and let the
unprescribed arrows obey the freshness rule. A nonempty closed walk
(indexed cyclically by `Fin (n+1)`) without immediate backtracking, also at
the cyclic join, uses only prescribed arrows. -/
theorem closed_walk_prescribed (A : Arrows V P N)
    (hF : ∀ q, A.pa q ∈ A.F ∧ A.pb q ∈ A.F) (hfresh : A.Fresh)
    {n : ℕ} (e : Fin (n + 1) → Edge N P) (r : Fin (n + 1) → Bool)
    (hclosed : ∀ i, A.tgt (e i) (r i) = A.src (e (i + 1)) (r (i + 1)))
    (hnb : ∀ i, ¬ (e (i + 1) = e i ∧ r (i + 1) ≠ r i)) :
    ∀ i, ∃ q, e i = .pres q := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨i₁, hi₁⟩ := hcon
  -- some arrow of the walk is unprescribed
  have hfree : ∃ t, ∃ i, e i = .free t := by
    cases h : e i₁ with
    | free t => exact ⟨t, i₁, h⟩
    | pres q => exact absurd h (hi₁ q)
  let S : Finset (Fin N) := Finset.univ.filter (fun t => ∃ i, e i = .free t)
  have hS : S.Nonempty := by
    obtain ⟨t, i, h⟩ := hfree
    exact ⟨t, by simp [S]; exact ⟨i, h⟩⟩
  -- the latest unprescribed arrow used by the walk
  set tm := S.max' hS with htm
  have hmax : ∀ s i, e i = .free s → s ≤ tm := by
    intro s i h
    apply Finset.le_max'
    simp [S]; exact ⟨i, h⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i, e i = .free tm := by
    have := S.max'_mem hS
    simp [S] at this
    exact this
  obtain ⟨hcF, hcp, hold⟩ := hfresh tm
  -- an arrow of the walk incident to `c tm` must be the arrow `tm` itself
  have key : ∀ j b, (A.src (e j) b = A.c tm ∨ A.tgt (e j) b = A.c tm) →
      e j = .free tm := by
    intro j b hj
    cases hej : e j with
    | pres q =>
      exfalso
      rw [hej] at hj
      have hends : A.src (Edge.pres q) b ∈ A.F ∧ A.tgt (Edge.pres q) b ∈ A.F := by
        cases b <;> simp [Arrows.src, Arrows.tgt, Arrows.head, Arrows.tail, hF q]
      rcases hj with h | h
      · exact hcF (h ▸ hends.1)
      · exact hcF (h ▸ hends.2)
    | free s =>
      have hs : s ≤ tm := hmax s j hej
      rcases lt_or_eq_of_le hs with hlt | heq
      · exfalso
        obtain ⟨h1, h2⟩ := hold s hlt
        rw [hej] at hj
        have hends : (A.src (Edge.free s) b = A.p s ∨ A.src (Edge.free s) b = A.c s) ∧
            (A.tgt (Edge.free s) b = A.p s ∨ A.tgt (Edge.free s) b = A.c s) := by
          cases b <;> simp [Arrows.src, Arrows.tgt, Arrows.head, Arrows.tail]
        rcases hj with h | h
        · rcases hends.1 with h' | h'
          · exact h1 (h.symm.trans h')
          · exact h2 (h.symm.trans h')
        · rcases hends.2 with h' | h'
          · exact h1 (h.symm.trans h')
          · exact h2 (h.symm.trans h')
      · rw [heq]
  cases hr : r i₀ with
  | false =>
    -- forwards into `c tm`; the next arrow leaves `c tm`
    have ht : A.tgt (e i₀) (r i₀) = A.c tm := by
      simp [Arrows.tgt, hr, hi₀, Arrows.head]
    have hsrc : A.src (e (i₀ + 1)) (r (i₀ + 1)) = A.c tm := by
      rw [← hclosed i₀, ht]
    have he1 : e (i₀ + 1) = .free tm := key _ _ (Or.inl hsrc)
    have hr1 : r (i₀ + 1) = true := by
      cases h1 : r (i₀ + 1) with
      | true => rfl
      | false =>
        exfalso
        rw [h1, he1] at hsrc
        simp [Arrows.src, Arrows.tail] at hsrc
        exact hcp hsrc.symm
    exact hnb i₀ ⟨by rw [he1, hi₀], by rw [hr1, hr]; decide⟩
  | true =>
    -- backwards out of `c tm`; the previous arrow enters `c tm`
    have hs : A.src (e i₀) (r i₀) = A.c tm := by
      simp [Arrows.src, hr, hi₀, Arrows.head]
    have hprev : (i₀ - 1) + 1 = i₀ := sub_add_cancel i₀ 1
    have htg : A.tgt (e (i₀ - 1)) (r (i₀ - 1)) = A.c tm := by
      rw [hclosed (i₀ - 1), hprev, hs]
    have he1 : e (i₀ - 1) = .free tm := key _ _ (Or.inr htg)
    have hr1 : r (i₀ - 1) = false := by
      cases h1 : r (i₀ - 1) with
      | false => rfl
      | true =>
        exfalso
        rw [h1, he1] at htg
        simp [Arrows.tgt, Arrows.tail] at htg
        exact hcp htg.symm
    refine hnb (i₀ - 1) ⟨?_, ?_⟩
    · rw [hprev, hi₀, he1]
    · rw [hprev, hr, hr1]; decide

/-- **The freshness rule is load-bearing.** Without it, two unprescribed
arrows between the same two vertices (a parallel pair) already give a nonempty
closed walk without immediate backtracking that uses no prescribed arrow. -/
theorem freshness_needed : ∃ (A : Arrows Bool Empty 2) (e : Fin 2 → Edge 2 Empty)
    (r : Fin 2 → Bool),
    (∀ i, A.tgt (e i) (r i) = A.src (e (i + 1)) (r (i + 1))) ∧
    (∀ i, ¬ (e (i + 1) = e i ∧ r (i + 1) ≠ r i)) ∧ ∃ i t, e i = .free t := by
  refine ⟨⟨fun _ => false, fun _ => true, Empty.elim, Empty.elim, ∅⟩,
    ![.free 0, .free 1], ![false, true], ?_, ?_, ⟨0, 0, rfl⟩⟩
  · intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> decide

/-! ## 2. The separation step for loops on `Z` (proof of Lemma 6) -/

/-- One step of a walk at level `m`: the regular template `τ` of a committed
chain prescribes the single pair `(a, τ a)` of `m`-gaps of the committed sites.
A forward step from `x` traverses the arrow with input `x`; a backward step
from `τ x` traverses the same arrow. In both cases the arrow is prescribed
exactly when `x = a`, and then both visited gaps are the designated ones. -/
theorem step_designated {G : Type} (τ : G → G) (hτ : Injective τ) (a x : G) :
    x = a ↔ τ x = τ a :=
  ⟨fun h => h ▸ rfl, fun h => hτ h⟩

/-- **Separation.** Along a cyclic walk, step `i` uses an injective template
`τ i` with designated input gap `a i`; it is traversed forwards
(`rev i = false`, from `γ i` to `γ (i+1) = τ i (γ i)`) or backwards
(`γ i = τ i (γ (i+1))`). The designated gaps `δ` of the visited points are
those of the commitments: forwards `δ i = a i`, `δ (i+1) = τ i (a i)`;
backwards `δ (i+1) = a i`, `δ i = τ i (a i)`. The arrow of step `i` is
prescribed iff its input gap is `a i`. If some visited gap differs from its
designated gap, the incoming and outgoing arrows there are unprescribed. -/
theorem separated_unprescribed {G : Type} {n : ℕ}
    (τ : Fin (n + 1) → G → G)
    (a γ δ : Fin (n + 1) → G) (rev : Fin (n + 1) → Bool)
    (hstep : ∀ i, if rev i then γ i = τ i (γ (i + 1)) else γ (i + 1) = τ i (γ i))
    (hdes : ∀ i, if rev i then δ (i + 1) = a i ∧ δ i = τ i (a i)
                 else δ i = a i ∧ δ (i + 1) = τ i (a i))
    (input : Fin (n + 1) → G)
    (hinput : ∀ i, input i = if rev i then γ (i + 1) else γ i)
    (k : Fin (n + 1)) (hk : γ k ≠ δ k) :
    input k ≠ a k ∧ input (k - 1) ≠ a (k - 1) := by
  have hprev : (k - 1) + 1 = k := sub_add_cancel k 1
  constructor
  · intro h
    apply hk
    have hs := hstep k
    have hd := hdes k
    rw [hinput k] at h
    cases hr : rev k <;> simp [hr] at hs hd h
    · rw [h, hd.1]
    · rw [hs, h, hd.2]
  · intro h
    apply hk
    have hs := hstep (k - 1)
    have hd := hdes (k - 1)
    rw [hinput (k - 1)] at h
    rw [hprev] at hs hd h
    cases hr : rev (k - 1) <;> simp [hr] at hs hd h
    · rw [hs, h, hd.2]
    · rw [h, hd.1]

/-! ## 3. Motions -/

section Motions

variable {W : Type*}

/-- A motion fixing `H` pointwise maps the complement of `H` into itself. -/
theorem maps_compl {a : Equiv.Perm W} {H : Set W} (ha : ∀ w ∈ H, a w = w)
    {w : W} (hw : w ∉ H) : a w ∉ H := by
  intro h
  have h2 : a w = w := a.injective (ha _ h)
  exact hw (h2 ▸ h)

/-- A motion supported in `H` (the identity off `H`) maps `H` into itself. -/
theorem maps_supp {b : Equiv.Perm W} {H : Set W} (hb : ∀ w ∉ H, b w = w)
    {w : W} (hw : w ∈ H) : b w ∈ H := by
  by_contra h
  have h2 : b w = w := b.injective (hb _ h)
  exact h (by rw [h2]; exact hw)

/-- The inverse of a motion supported in `H` is supported in `H`. -/
theorem inv_supp {b : Equiv.Perm W} {H : Set W} (hb : ∀ w ∉ H, b w = w) :
    ∀ w ∉ H, b⁻¹ w = w := by
  intro w hw
  rw [Equiv.Perm.inv_eq_iff_eq]
  exact (hb w hw).symm

/-- **Commutation** (line 851). If `a` fixes `H` pointwise and `b` is
supported in `H`, then `a` and `b` commute. -/
theorem commute_fix_supp {a b : Equiv.Perm W} {H : Set W}
    (ha : ∀ w ∈ H, a w = w) (hb : ∀ w ∉ H, b w = w) : a * b = b * a := by
  ext w
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hw : w ∈ H
  · rw [ha _ (maps_supp hb hw), ha _ hw]
  · rw [hb _ hw, hb _ (maps_compl ha hw)]

/-- Hence `(b a)⁻¹ = b⁻¹ a⁻¹`: the inverse of a high change is again a
postcomposition of the old inverse. -/
theorem inv_high_change {a b : Equiv.Perm W} {H : Set W}
    (ha : ∀ w ∈ H, a w = w) (hb : ∀ w ∉ H, b w = w) :
    (b * a)⁻¹ = b⁻¹ * a⁻¹ := by
  have hc : Commute a b := commute_fix_supp ha hb
  rw [mul_inv_rev]
  exact hc.inv_inv.eq

/-- A test equal to `1` on `H` is unchanged by any motion supported in `H`
(Lemma 2(a), last sentence). -/
theorem test_unchanged {b : Equiv.Perm W} {H : Set W} (hb : ∀ w ∉ H, b w = w)
    (d : W → ℝ) (hd : ∀ w ∈ H, d w = 1) (y : W) : d (b y) = d y := by
  by_cases hy : y ∈ H
  · rw [hd _ (maps_supp hb hy), hd _ hy]
  · rw [hb _ hy]

/-- **Stabilization along a chain of high changes** (lines 809–822).
`a (k+1) = b k * a k`, where `b k` is supported in `H k`, the motion `a k`
fixes `H k` pointwise and the regions `H k` decrease (the cutoffs increase).
Then from stage `k` on, the motions and their inverses no longer change off
`H k`. -/
theorem chain_stable (a b : ℕ → Equiv.Perm W) (H : ℕ → Set W)
    (hH : ∀ k, H (k + 1) ⊆ H k) (hstep : ∀ k, a (k + 1) = b k * a k)
    (hb : ∀ k, ∀ w ∉ H k, b k w = w) (ha : ∀ k, ∀ w ∈ H k, a k w = w) :
    ∀ k n, k ≤ n → ∀ w ∉ H k, a n w = a k w ∧ (a n)⁻¹ w = (a k)⁻¹ w := by
  have hanti : Antitone H := antitone_nat_of_succ_le hH
  intro k n hkn
  induction n, hkn using Nat.le_induction with
  | base => intro w _; exact ⟨rfl, rfl⟩
  | succ n hkn ih =>
    intro w hw
    obtain ⟨ih1, ih2⟩ := ih w hw
    have hwn : w ∉ H n := fun h => hw (hanti hkn h)
    have hakw : a k w ∉ H n := fun h => maps_compl (ha k) hw (hanti hkn h)
    constructor
    · rw [hstep n, Equiv.Perm.coe_mul, Function.comp_apply, ih1, hb n _ hakw]
    · rw [hstep n, mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply,
        inv_supp (hb n) w hwn, ih2]

/-- **Retention of tests for a field and for its inverse** (lines 827–855).
Along such a chain, a test equal to `1` on `H k` takes the same value on
`a n y` as on `a k y`, and on `(a n)⁻¹ y` as on `(a k)⁻¹ y`, for every input
`y`. So a finite initial segment of installations gives the true values of
every test with anchors below the next cutoff, in both directions. -/
theorem chain_tests (a b : ℕ → Equiv.Perm W) (H : ℕ → Set W)
    (hH : ∀ k, H (k + 1) ⊆ H k) (hstep : ∀ k, a (k + 1) = b k * a k)
    (hb : ∀ k, ∀ w ∉ H k, b k w = w) (ha : ∀ k, ∀ w ∈ H k, a k w = w)
    (d : W → ℝ) (k : ℕ) (hd : ∀ w ∈ H k, d w = 1) :
    ∀ n, k ≤ n → ∀ y, d (a n y) = d (a k y) ∧ d ((a n)⁻¹ y) = d ((a k)⁻¹ y) := by
  have hanti : Antitone H := antitone_nat_of_succ_le hH
  intro n hkn
  induction n, hkn using Nat.le_induction with
  | base => intro y; exact ⟨rfl, rfl⟩
  | succ n hkn ih =>
    intro y
    have hdn : ∀ w ∈ H n, d w = 1 := fun w hw => hd w (hanti hkn hw)
    obtain ⟨ih1, ih2⟩ := ih y
    constructor
    · rw [hstep n, Equiv.Perm.coe_mul, Function.comp_apply,
        test_unchanged (hb n) d hdn, ih1]
    · rw [hstep n, inv_high_change (ha n) (hb n), Equiv.Perm.coe_mul,
        Function.comp_apply, test_unchanged (inv_supp (hb n)) d hdn, ih2]

end Motions

/-! ## 4. The test metric -/

/-- Partial sums of the test metric when the first `t` tests vanish. -/
theorem partial_tail (s : ℕ → ℝ) (t : ℕ)
    (h1 : ∀ i, s i ≤ 1) (hz : ∀ i < t, s i = 0) :
    ∀ n, ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) * s i ≤ (1 / 2) ^ t := by
  have hlow : ∀ n, n ≤ t → ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) * s i = 0 := by
    intro n hn
    apply Finset.sum_eq_zero
    intro i hi
    rw [hz i (lt_of_lt_of_le (Finset.mem_range.mp hi) hn), mul_zero]
  have hhigh : ∀ n, t ≤ n →
      ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1) * s i ≤ (1 / 2) ^ t - (1 / 2) ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [hlow t le_rfl, sub_self]
    | succ n hn ih =>
      rw [Finset.sum_range_succ]
      have hs : (1 / 2 : ℝ) ^ (n + 1) * s n ≤ (1 / 2) ^ (n + 1) := by
        have := h1 n
        have hp : (0 : ℝ) ≤ (1 / 2) ^ (n + 1) := by positivity
        nlinarith
      have hpow : (1 / 2 : ℝ) ^ n = 2 * (1 / 2) ^ (n + 1) := by
        rw [pow_succ]; ring
      linarith
  intro n
  rcases le_total n t with hn | hn
  · rw [hlow n hn]; positivity
  · have := hhigh n hn
    have hp : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
    linarith

/-- **Threshold estimate** (§6). If the first `t` tests are unchanged and
every test difference is at most `1`, the test distance is at most `2^{-t}`.
Here `s i` is the sup-difference of test number `i + 1`. -/
theorem tail_le (s : ℕ → ℝ) (t : ℕ) (h0 : ∀ i, 0 ≤ s i) (h1 : ∀ i, s i ≤ 1)
    (hz : ∀ i < t, s i = 0) :
    ∑' i, (1 / 2 : ℝ) ^ (i + 1) * s i ≤ (1 / 2) ^ t :=
  Real.tsum_le_of_sum_range_le (fun i => by have := h0 i; positivity)
    (partial_tail s t h1 hz)

/-- Summability of the test metric. -/
theorem metric_summable (s : ℕ → ℝ) (h0 : ∀ i, 0 ≤ s i) (h1 : ∀ i, s i ≤ 1) :
    Summable (fun i => (1 / 2 : ℝ) ^ (i + 1) * s i) := by
  refine Summable.of_nonneg_of_le (fun i => by have := h0 i; positivity)
    (fun i => ?_) ((summable_geometric_two).mul_left (1 / 2))
  have hp : (0 : ℝ) ≤ (1 / 2) ^ (i + 1) := by positivity
  have := h1 i
  calc (1 / 2 : ℝ) ^ (i + 1) * s i ≤ (1 / 2) ^ (i + 1) := by nlinarith
    _ = 1 / 2 * (1 / 2) ^ i := by rw [pow_succ]; ring

/-- **A single test** (display (11)). The sup-difference of test number
`j + 1` is at most `2^{j+1}` times the test distance. -/
theorem single_test (s : ℕ → ℝ) (h0 : ∀ i, 0 ≤ s i) (h1 : ∀ i, s i ≤ 1) (j : ℕ) :
    s j ≤ 2 ^ (j + 1) * ∑' i, (1 / 2 : ℝ) ^ (i + 1) * s i := by
  have hle : (1 / 2 : ℝ) ^ (j + 1) * s j ≤ ∑' i, (1 / 2 : ℝ) ^ (i + 1) * s i :=
    (metric_summable s h0 h1).le_tsum j (fun i _ => by have := h0 i; positivity)
  have h2 : (2 : ℝ) ^ (j + 1) * (1 / 2) ^ (j + 1) = 1 := by
    rw [← mul_pow]; norm_num
  have hp : (0 : ℝ) ≤ 2 ^ (j + 1) := by positivity
  calc s j = 2 ^ (j + 1) * ((1 / 2) ^ (j + 1) * s j) := by rw [← mul_assoc, h2, one_mul]
    _ ≤ 2 ^ (j + 1) * ∑' i, (1 / 2 : ℝ) ^ (i + 1) * s i :=
        mul_le_mul_of_nonneg_left hle hp

/-! ## 5. Metric bookkeeping in Lemma 7 and Section 7 -/

/-- The constants of Lemma 7: with `r' = max r (δ/4)` and
`λ = (δ - r')/3` one has `λ > 0` and `r' + λ < δ`. -/
theorem arc_constants {r δ : ℝ} (hr0 : 0 ≤ r) (hr : r < δ) :
    0 < (δ - max r (δ / 4)) / 3 ∧ max r (δ / 4) + (δ - max r (δ / 4)) / 3 < δ := by
  have hδ : 0 < δ := lt_of_le_of_lt hr0 hr
  have hm : max r (δ / 4) < δ := max_lt hr (by linarith)
  constructor <;> linarith

/-- The uniform bound of Lemma 7 on a noncentral band: a motion within
`λ_j/4 ≤ λ` of the background `K_j`, which is within `r ≤ r'` of `h`. -/
theorem band_bound {X : Type*} [PseudoMetricSpace X] {g K h : X} {lam lamj r r' : ℝ}
    (hg : dist g K < lamj / 4) (hj : lamj ≤ lam) (hK : dist K h ≤ r) (hr : r ≤ r')
    (hl : 0 ≤ lamj) : dist g h < r' + lam := by
  have := dist_triangle g K h
  linarith

/-- **Nested balls** (Section 7, condition (i)). If the attachment motion `gp`
has margin `μ` inside `B(h, δ)`, and `hi` approximates it within `η/2` with
`3η/2 < μ`, then `gp ∈ B(hi, η) ⊆ B(h, δ)`. -/
theorem ball_nest {X : Type*} [PseudoMetricSpace X] {h hi gp : X} {δ μ η : ℝ}
    (hgp : dist gp h ≤ δ - μ) (hi' : dist gp hi < η / 2) (hη : 3 * η / 2 < μ) :
    gp ∈ Metric.ball hi η ∧ Metric.ball hi η ⊆ Metric.ball h δ := by
  have hd := dist_nonneg (x := gp) (y := hi)
  constructor
  · rw [Metric.mem_ball]; linarith
  · intro g hg
    rw [Metric.mem_ball] at hg ⊢
    have h1 := dist_triangle g hi h
    have h2 := dist_triangle hi gp h
    rw [dist_comm] at hi'
    linarith

/-- Two motions in a common ball of radius `δ` are within `2δ`; with
`single_test` this is the constant `2^{j+1} δ_i` of display (11). -/
theorem common_ball {X : Type*} [PseudoMetricSpace X] {c g g' : X} {δ : ℝ}
    (hg : dist g c < δ) (hg' : dist g' c < δ) : dist g g' < 2 * δ := by
  have := dist_triangle g c g'
  rw [dist_comm c g'] at this
  linarith

/-! ## 6. "These tests suffice" (Lemma 5) -/

/-- A trajectory `x 0, …, x s` either has pairwise distinct positions before
the last, or has a prefix `x 0, …, x k` (`k < s`) with distinct positions
before `x k` that ends at its first repeated position. -/
theorem first_repeat {α : Type*} (x : ℕ → α) (s : ℕ) :
    (∀ i < s, ∀ j < i, x i ≠ x j) ∨
    ∃ k < s, (∃ j < k, x k = x j) ∧ ∀ i < k, ∀ j < i, x i ≠ x j := by
  classical
  by_cases h : ∃ k, k < s ∧ ∃ j < k, x k = x j
  · right
    have hk := Nat.find_spec h
    refine ⟨Nat.find h, hk.1, hk.2, ?_⟩
    intro i hi j hj hij
    exact Nat.find_min h hi ⟨lt_trans hi hk.1, j, hj, hij⟩
  · left
    push Not at h
    intro i hi j hj
    exact h i hi j hj

/-! ## 7. One nonprincipal ultrafilter (Lemma 6) -/

/-- The passive levels of the two provisional matches partition a cofinite
set of levels, so exactly one of them belongs to `U`. -/
theorem uf_select (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite)
    (A B : Set ℕ) (hAB : Disjoint A B) (N : ℕ) (hcov : ∀ n ≥ N, n ∈ A ∪ B) :
    (A ∈ U ∧ B ∉ U) ∨ (B ∈ U ∧ A ∉ U) := by
  have htail : Set.Ici N ∈ U := by
    have hc : Set.Ici N ∈ (Filter.cofinite : Filter ℕ) := by
      rw [Filter.mem_cofinite]
      have : (Set.Ici N)ᶜ = Set.Iio N := by ext n; simp
      rw [this]; exact Set.finite_Iio N
    exact Ultrafilter.mem_coe.mp (hU hc)
  have hunion : A ∪ B ∈ U := U.mem_of_superset htail (fun n hn => hcov n hn)
  have hnot : ¬ (A ∈ U ∧ B ∈ U) := by
    rintro ⟨hA, hB⟩
    have := U.inter_mem hA hB
    rw [Set.disjoint_iff_inter_eq_empty.mp hAB] at this
    exact Ultrafilter.empty_notMem this
  rcases Ultrafilter.union_mem_iff.mp hunion with hA | hB
  · exact Or.inl ⟨hA, fun hB => hnot ⟨hA, hB⟩⟩
  · exact Or.inr ⟨hB, fun hA => hnot ⟨hA, hB⟩⟩

/-- Finitely many retained matches have unboundedly many common passive
levels. -/
theorem uf_common (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ Filter.cofinite)
    {k : ℕ} (A : Fin k → Set ℕ) (hA : ∀ i, A i ∈ U) :
    ∀ N, ∃ n ≥ N, ∀ i, n ∈ A i := by
  intro N
  by_contra hcon
  push Not at hcon
  have hI : (⋂ i, A i) ∈ U := Filter.iInter_mem.mpr hA
  have hfin : (Set.Iio N)ᶜ ∈ U :=
    Ultrafilter.mem_coe.mp (hU (Set.finite_Iio N).compl_mem_cofinite)
  have := U.inter_mem hI hfin
  have hempty : (⋂ i, A i) ∩ (Set.Iio N)ᶜ = ∅ := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_Iio,
      not_lt, Set.mem_empty_iff_false, iff_false, not_and]
    intro hall hn
    obtain ⟨i, hi⟩ := hcon n hn
    exact hi (hall i)
  rw [hempty] at this
  exact Ultrafilter.empty_notMem this

/-! ## 8. Exhaustion of terminals (Section 7) -/

/-- A terminal of index `K` that is never used would force distinct
terminals of smaller index to be used at infinitely many generations. -/
theorem no_infinite_earlier (K : ℕ) (g : ℕ → ℕ) (hg : Injective g)
    (hlt : ∀ n, g n < K) : False := by
  have : Injective (fun n => (⟨g n, hlt n⟩ : Fin K)) := by
    intro a b h
    apply hg
    simpa using congrArg Fin.val h
  exact not_injective_infinite_finite _ this

/-! ## 9. Monotone maps through a fine mesh (Lemma 5, forcing one exclusion) -/

/-- On one mesh cell `[a, b]`: a monotone map `f` through the pairs
`(a, qa)`, `(b, qb)` and a monotone map `g` passing within `ε` of them differ
by at most `(qb - qa) + ε`. -/
theorem mesh_cell {f g : ℝ → ℝ} {a b x qa qb ε τ : ℝ}
    (hf : MonotoneOn f (Set.Icc a b)) (hg : MonotoneOn g (Set.Icc a b))
    (hx : x ∈ Set.Icc a b) (hfa : f a = qa) (hfb : f b = qb)
    (hga : |g a - qa| ≤ ε) (hgb : |g b - qb| ≤ ε) (hq : qb - qa ≤ τ) :
    |f x - g x| ≤ τ + ε := by
  have hab : a ≤ b := le_trans hx.1 hx.2
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have f1 := hf ha hx hx.1
  have f2 := hf hx hb hx.2
  have g1 := hg ha hx hx.1
  have g2 := hg hx hb hx.2
  have ea := abs_le.mp hga
  have eb := abs_le.mp hgb
  rw [abs_le]
  constructor <;> linarith

/-- Every point of `[p 0, p N]` lies in some mesh cell. -/
theorem mesh_find (p : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) {x : ℝ}
    (hx : x ∈ Set.Icc (p 0) (p N)) : ∃ k < N, p k ≤ x ∧ x ≤ p (k + 1) := by
  induction N, hN using Nat.le_induction with
  | base => exact ⟨0, Nat.one_pos, hx.1, hx.2⟩
  | succ N hN ih =>
    by_cases h : x ≤ p N
    · obtain ⟨k, hk, h1, h2⟩ := ih ⟨hx.1, h⟩
      exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
    · exact ⟨N, Nat.lt_succ_self N, le_of_lt (not_le.mp h), hx.2⟩

/-- **Uniform closeness through a mesh.** Let `f` be any monotone completion
through the forced pairs `(p k, q k)` and let `g` be the modified map, passing
within `ε` of every forced pair. If consecutive outputs differ by at most `τ`,
then `|f - g| ≤ τ + ε` on the whole hull. Applied to inverses with the roles
of inputs and outputs exchanged, the same bound holds for the inverse maps. -/
theorem mesh_uniform {f g : ℝ → ℝ} {p q : ℕ → ℝ} {N : ℕ} {ε τ : ℝ} (hN : 1 ≤ N)
    (hp : Monotone p)
    (hf : MonotoneOn f (Set.Icc (p 0) (p N))) (hg : MonotoneOn g (Set.Icc (p 0) (p N)))
    (hfq : ∀ k ≤ N, f (p k) = q k) (hgq : ∀ k ≤ N, |g (p k) - q k| ≤ ε)
    (hstep : ∀ k < N, q (k + 1) - q k ≤ τ) :
    ∀ x ∈ Set.Icc (p 0) (p N), |f x - g x| ≤ τ + ε := by
  intro x hx
  obtain ⟨k, hk, h1, h2⟩ := mesh_find p hN hx
  have hsub : Set.Icc (p k) (p (k + 1)) ⊆ Set.Icc (p 0) (p N) := by
    intro y hy
    exact ⟨le_trans (hp (Nat.zero_le k)) hy.1, le_trans hy.2 (hp hk)⟩
  exact mesh_cell (hf.mono hsub) (hg.mono hsub) ⟨h1, h2⟩ (hfq k hk.le) (hfq (k + 1) hk)
    (hgq k hk.le) (hgq (k + 1) hk) (hstep k hk)

end Erdos910Steps
