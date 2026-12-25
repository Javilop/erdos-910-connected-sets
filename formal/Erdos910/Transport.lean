/-
Erdős 910 paper (Javilop/erdos-910-connected-sets, commit 4ab7513).

Lemma 5 (Simultaneous maps), step "Labels":
  "An orbit for these partial homeomorphisms meeting the old interior set has just one old
   point and unique reduced transport from it. Indeed two different reduced paths to the same
   point would give a nonempty reduced return by reversing one and cancelling. Extend the old
   labels along those paths by the products of the prescribed motions, using inverses for
   reverse steps."
Lemma 6 (Band matching), step "Excluding loops on the remaining points":
  "Cancel opposite first and last letters by starting at the next point of the actual
   trajectory until the word is cyclically reduced. A nonempty reduced word leaves a nonempty
   word by this operation." and "Choose a representative in each orbit of Z ... Transport ...
   The absence of nonempty reduced returns gives well-defined labels."

Model.  Points form a type `A`; letters (template or request names and their inverses) form a
type `L` with a fixed-point-free involution `inv`.  The partial bijection of a letter is a
relation `R ℓ`, functional, with `R (inv ℓ)` its converse.  A path from `y` is a list of steps
`(ℓ, z)` ("apply `ℓ`, arriving at `z`").  It is reduced if no letter is immediately followed by
its inverse.
-/
import Mathlib

namespace Erdos910.Transport

variable {A L : Type*}

section Paths

variable (R : L → A → A → Prop)

/-- `ValidFrom R y p`: `p` is an actual trajectory starting at `y`. -/
def ValidFrom : A → List (L × A) → Prop
  | _, [] => True
  | y, s :: t => R s.1 y s.2 ∧ ValidFrom s.2 t

/-- End point of a path starting at `y`. -/
def endFrom : A → List (L × A) → A
  | y, [] => y
  | _, s :: t => endFrom s.2 t

variable (inv : L → L)

/-- Reduced: no letter is immediately followed by its inverse. -/
def Reduced (p : List (L × A)) : Prop :=
  (p.map Prod.fst).IsChain fun a b => b ≠ inv a

/-- The reverse trajectory of a path starting at `y` (it starts at `endFrom y p`). -/
def revFrom : A → List (L × A) → List (L × A)
  | _, [] => []
  | y, s :: t => revFrom s.2 t ++ [(inv s.1, y)]

end Paths

variable {R : L → A → A → Prop} {inv : L → L}

@[simp] lemma validFrom_nil (y : A) : ValidFrom R y [] := trivial

@[simp] lemma validFrom_cons (y : A) (s : L × A) (t : List (L × A)) :
    ValidFrom R y (s :: t) ↔ R s.1 y s.2 ∧ ValidFrom R s.2 t := Iff.rfl

@[simp] lemma endFrom_nil (y : A) : endFrom y ([] : List (L × A)) = y := rfl

@[simp] lemma endFrom_cons (y : A) (s : L × A) (t : List (L × A)) :
    endFrom y (s :: t) = endFrom s.2 t := rfl

lemma validFrom_append (y : A) (p q : List (L × A)) :
    ValidFrom R y (p ++ q) ↔ ValidFrom R y p ∧ ValidFrom R (endFrom y p) q := by
  induction p generalizing y with
  | nil => simp
  | cons s t ih => simp [ih, and_assoc]

lemma endFrom_append (y : A) (p q : List (L × A)) :
    endFrom y (p ++ q) = endFrom (endFrom y p) q := by
  induction p generalizing y with
  | nil => rfl
  | cons s t ih => exact ih s.2

lemma endFrom_revFrom (y : A) (p : List (L × A)) :
    endFrom (endFrom y p) (revFrom inv y p) = y := by
  induction p generalizing y with
  | nil => rfl
  | cons s t ih =>
    simp only [endFrom_cons, revFrom, endFrom_append, ih, endFrom_nil]

lemma validFrom_revFrom (hinv : ∀ ℓ x y, R (inv ℓ) y x ↔ R ℓ x y) (y : A)
    (p : List (L × A)) (hp : ValidFrom R y p) :
    ValidFrom R (endFrom y p) (revFrom inv y p) := by
  induction p generalizing y with
  | nil => trivial
  | cons s t ih =>
    obtain ⟨h1, h2⟩ := hp
    simp only [endFrom_cons, revFrom, validFrom_append, endFrom_revFrom]
    exact ⟨ih s.2 h2, by simpa using (hinv s.1 y s.2).2 h1⟩

lemma map_fst_revFrom (y : A) (p : List (L × A)) :
    (revFrom inv y p).map Prod.fst = (p.map fun s => inv s.1).reverse := by
  induction p generalizing y with
  | nil => rfl
  | cons s t ih => simp [revFrom, ih]

lemma reduced_revFrom (hinvol : ∀ ℓ, inv (inv ℓ) = ℓ) (y : A) (p : List (L × A))
    (hp : Reduced inv p) : Reduced inv (revFrom inv y p) := by
  unfold Reduced at *
  rw [map_fst_revFrom, List.isChain_reverse, List.isChain_map]
  rw [List.isChain_map] at hp
  refine hp.imp ?_
  intro a b hab heq
  apply hab
  rw [heq, hinvol]

lemma revFrom_append (y : A) (p q : List (L × A)) :
    revFrom inv y (p ++ q) = revFrom inv (endFrom y p) q ++ revFrom inv y p := by
  induction p generalizing y with
  | nil => simp [revFrom]
  | cons s t ih => simp [revFrom, ih]

lemma revFrom_revFrom (hinvol : ∀ ℓ, inv (inv ℓ) = ℓ) (y : A) (p : List (L × A)) :
    revFrom inv (endFrom y p) (revFrom inv y p) = p := by
  induction p generalizing y with
  | nil => rfl
  | cons s t ih =>
    simp only [endFrom_cons, revFrom, revFrom_append, endFrom_revFrom, ih, hinvol]
    rfl

lemma reduced_tail {s : L × A} {t : List (L × A)} (h : Reduced inv (s :: t)) :
    Reduced inv t := by
  unfold Reduced at *
  simpa using h.tail

/-- Core of "unique reduced transport", stated for paths leaving a common point `y`: two
reduced trajectories from `y` that both end in the old set `O` coincide, provided there is no
nonempty reduced trajectory from `O` to `O`. -/
theorem reduced_paths_to_old_unique (hinv : ∀ ℓ x y, R (inv ℓ) y x ↔ R ℓ x y)
    (hfun : ∀ ℓ x y y', R ℓ x y → R ℓ x y' → y = y') (hinvol : ∀ ℓ, inv (inv ℓ) = ℓ)
    {O : Set A}
    (noReturn : ∀ y p, p ≠ [] → ValidFrom R y p → Reduced inv p → y ∈ O →
      endFrom y p ∈ O → False) :
    ∀ (r₁ r₂ : List (L × A)) (y : A), ValidFrom R y r₁ → ValidFrom R y r₂ →
      Reduced inv r₁ → Reduced inv r₂ → endFrom y r₁ ∈ O → endFrom y r₂ ∈ O → r₁ = r₂ := by
  intro r₁
  induction r₁ with
  | nil =>
    intro r₂ y _ h₂ _ hr₂ hy he₂
    cases r₂ with
    | nil => rfl
    | cons s t => exact (noReturn y _ (List.cons_ne_nil _ _) h₂ hr₂ hy he₂).elim
  | cons s₁ t₁ ih =>
    intro r₂ y h₁ h₂ hr₁ hr₂ he₁ he₂
    cases r₂ with
    | nil =>
      exact (noReturn y _ (List.cons_ne_nil _ _) h₁ hr₁ he₂ he₁).elim
    | cons s₂ t₂ =>
      obtain ⟨ℓ₁, z₁⟩ := s₁
      obtain ⟨ℓ₂, z₂⟩ := s₂
      by_cases hℓ : ℓ₁ = ℓ₂
      · subst hℓ
        have hz : z₁ = z₂ := hfun ℓ₁ y z₁ z₂ h₁.1 h₂.1
        subst hz
        rw [ih t₂ z₁ h₁.2 h₂.2 (reduced_tail hr₁) (reduced_tail hr₂) he₁ he₂]
      · -- reverse the first path and continue along the second: a nonempty reduced return
        exfalso
        set r₁ : List (L × A) := (ℓ₁, z₁) :: t₁ with hr₁def
        set r₂ : List (L × A) := (ℓ₂, z₂) :: t₂ with hr₂def
        have hv : ValidFrom R (endFrom y r₁) (revFrom inv y r₁ ++ r₂) := by
          rw [validFrom_append, endFrom_revFrom]
          exact ⟨validFrom_revFrom hinv y r₁ h₁, h₂⟩
        have hend : endFrom (endFrom y r₁) (revFrom inv y r₁ ++ r₂) = endFrom y r₂ := by
          rw [endFrom_append, endFrom_revFrom]
        have hred : Reduced inv (revFrom inv y r₁ ++ r₂) := by
          unfold Reduced
          rw [List.map_append, List.isChain_append]
          refine ⟨reduced_revFrom hinvol y r₁ hr₁, hr₂, ?_⟩
          intro a ha b hb
          have ha' : a = inv ℓ₁ := by
            simp [hr₁def, revFrom] at ha
            exact ha.symm
          have hb' : b = ℓ₂ := by
            simp [hr₂def] at hb
            exact hb.symm
          rw [ha', hb', hinvol]
          exact fun h => hℓ h.symm
        exact noReturn _ _ (by simp [hr₂def]) hv hred he₁ (hend ▸ he₂)

/-- **Unique reduced transport** (Lemma 5, "Labels"; Lemma 6, "Excluding loops").  If no
nonempty reduced trajectory runs from the old set `O` back into `O`, then any point is reached
from at most one old point, by at most one reduced trajectory. -/
theorem reduced_transport_unique (hinv : ∀ ℓ x y, R (inv ℓ) y x ↔ R ℓ x y)
    (hfun : ∀ ℓ x y y', R ℓ x y → R ℓ x y' → y = y') (hinvol : ∀ ℓ, inv (inv ℓ) = ℓ)
    {O : Set A}
    (noReturn : ∀ y p, p ≠ [] → ValidFrom R y p → Reduced inv p → y ∈ O →
      endFrom y p ∈ O → False)
    {x x' : A} {p q : List (L × A)} (hx : x ∈ O) (hx' : x' ∈ O)
    (hp : ValidFrom R x p) (hq : ValidFrom R x' q) (hpr : Reduced inv p)
    (hqr : Reduced inv q) (hpq : endFrom x p = endFrom x' q) :
    x = x' ∧ p = q := by
  have h := reduced_paths_to_old_unique hinv hfun hinvol noReturn (revFrom inv x p)
    (revFrom inv x' q) (endFrom x p) (validFrom_revFrom hinv x p hp)
    (hpq ▸ validFrom_revFrom hinv x' q hq) (reduced_revFrom hinvol x p hpr)
    (reduced_revFrom hinvol x' q hqr) (by rw [endFrom_revFrom]; exact hx)
    (by rw [hpq, endFrom_revFrom]; exact hx')
  have hxx' : x = x' := by
    have e1 := endFrom_revFrom (inv := inv) x p
    have e2 := endFrom_revFrom (inv := inv) x' q
    rw [← e1, ← e2, h, hpq]
  subst hxx'
  refine ⟨rfl, ?_⟩
  rw [← revFrom_revFrom hinvol x p, ← revFrom_revFrom hinvol x q, h, hpq]

/-- Cyclically reduced: reduced, and the last letter is not the inverse of the first. -/
def CycReduced (inv : L → L) (p : List (L × A)) : Prop :=
  Reduced inv p ∧ ∀ a ∈ (p.map Prod.fst).head?, ∀ b ∈ (p.map Prod.fst).getLast?, a ≠ inv b

/-- Lemma 6, "Excluding loops": cancelling opposite first and last letters of a nonempty
reduced closed trajectory, "by starting at the next point of the actual trajectory", ends with
a nonempty cyclically reduced closed trajectory. -/
theorem exists_cycReduced (hinv : ∀ ℓ x y, R (inv ℓ) y x ↔ R ℓ x y)
    (hfun : ∀ ℓ x y y', R ℓ x y → R ℓ x y' → y = y') (hinvol : ∀ ℓ, inv (inv ℓ) = ℓ)
    (hfree : ∀ ℓ, inv ℓ ≠ ℓ) :
    ∀ (n : ℕ) (x : A) (p : List (L × A)), p.length ≤ n → p ≠ [] → ValidFrom R x p →
      Reduced inv p → endFrom x p = x →
      ∃ x' p', p' ≠ [] ∧ ValidFrom R x' p' ∧ CycReduced inv p' ∧ endFrom x' p' = x' := by
  intro n
  induction n with
  | zero =>
    intro x p hlen hne
    exact absurd (List.length_eq_zero_iff.1 (Nat.le_zero.1 hlen)) hne
  | succ n ih =>
    intro x p hlen hne hv hr hcl
    by_cases hc : CycReduced inv p
    · exact ⟨x, p, hne, hv, hc, hcl⟩
    -- the first letter is the inverse of the last
    have hbad : ∃ a ∈ (p.map Prod.fst).head?, ∃ b ∈ (p.map Prod.fst).getLast?, a = inv b := by
      by_contra hno
      push Not at hno
      exact hc ⟨hr, hno⟩
    obtain ⟨a, ha, b, hb, hab⟩ := hbad
    obtain ⟨s₁, t, rfl⟩ : ∃ s₁ t, p = s₁ :: t := List.exists_cons_of_ne_nil hne
    have ha' : a = s₁.1 := by simpa using ha.symm
    rcases List.eq_nil_or_concat' t with ht | ⟨m, sₗ, rfl⟩
    · -- a single letter that is its own inverse's inverse: impossible
      subst ht
      have hb' : b = s₁.1 := by simpa using hb.symm
      rw [ha', hb'] at hab
      exact absurd hab.symm (hfree _)
    · have hb' : b = sₗ.1 := by
        have : (List.map Prod.fst (s₁ :: (m ++ [sₗ]))).getLast? = some sₗ.1 := by
          rw [← List.cons_append, List.map_append]
          exact List.getLast?_concat
        rw [this] at hb
        simpa using hb.symm
      rw [ha', hb'] at hab
      -- the trajectory: x → s₁.2 → (along m) → w → x by sₗ
      have hv' := hv
      rw [← List.cons_append, validFrom_append] at hv'
      obtain ⟨⟨h1, hm⟩, hlast⟩ := hv'
      simp only [endFrom_cons, validFrom_cons, validFrom_nil, and_true] at hlast hm
      have hclose : endFrom x (s₁ :: (m ++ [sₗ])) = sₗ.2 := by
        rw [← List.cons_append, endFrom_append]
        rfl
      rw [hclose] at hcl
      -- `w = endFrom s₁.2 m` satisfies `R sₗ.1 w x`, so `R s₁.1 x w`, hence `w = s₁.2`
      have hw : endFrom s₁.2 m = s₁.2 := by
        have hR : R sₗ.1 (endFrom s₁.2 m) x := hcl ▸ hlast
        have hR' : R s₁.1 x (endFrom s₁.2 m) := by
          rw [hab] at h1 ⊢
          exact (hinv sₗ.1 (endFrom s₁.2 m) x).2 hR
        exact hfun _ _ _ _ hR' h1
      have hmne : m ≠ [] := by
        rintro rfl
        -- then `s₁, sₗ` is a backtrack, contradicting reducedness
        have : sₗ.1 ≠ inv s₁.1 := by
          unfold Reduced at hr
          simpa using hr
        apply this
        rw [hab, hinvol]
      have hmr : Reduced inv m := by
        unfold Reduced at hr ⊢
        refine hr.infix ?_
        refine ⟨[s₁.1], [sₗ.1], ?_⟩
        simp
      have hlen' : m.length ≤ n := by
        simp at hlen
        omega
      exact ih s₁.2 m hlen' hmne hm hmr hw

section Labels

variable {G V : Type*} [Group G] [MulAction G V]

/-- Transport of a label along a trajectory: apply the motion of each letter in turn
("the products of the prescribed motions, using inverses for reverse steps"). -/
def transport (h : L → G) (p : List (L × A)) (v : V) : V :=
  p.foldl (fun v s => h s.1 • v) v

lemma transport_append (h : L → G) (p q : List (L × A)) (v : V) :
    transport h (p ++ q) v = transport h q (transport h p v) := by
  simp [transport, List.foldl_append]

lemma transport_singleton (h : L → G) (s : L × A) (v : V) :
    transport h [s] v = h s.1 • v := rfl

/-- One step along a letter from the end of a reduced transport gives again a reduced
transport from the same old point, whose label is moved by the motion of that letter. -/
theorem transport_step (hinv : ∀ ℓ x y, R (inv ℓ) y x ↔ R ℓ x y)
    (hfun : ∀ ℓ x y y', R ℓ x y → R ℓ x y' → y = y') (h : L → G)
    (hh : ∀ ℓ, h (inv ℓ) = (h ℓ)⁻¹) (v : V)
    {x : A} {p : List (L × A)} (hp : ValidFrom R x p) (hpr : Reduced inv p)
    {ℓ : L} {y' : A} (hR : R ℓ (endFrom x p) y') :
    ∃ p', ValidFrom R x p' ∧ Reduced inv p' ∧ endFrom x p' = y' ∧
      transport h p' v = h ℓ • transport h p v := by
  rcases List.eq_nil_or_concat' p with rfl | ⟨q, s, rfl⟩
  · refine ⟨[(ℓ, y')], ⟨hR, trivial⟩, ?_, rfl, rfl⟩
    simp [Reduced]
  · rw [validFrom_append] at hp
    obtain ⟨hq, hs, -⟩ := hp
    have hend : endFrom x (q ++ [s]) = s.2 := by rw [endFrom_append]; rfl
    rw [hend] at hR
    by_cases hℓ : ℓ = inv s.1
    · -- immediate reversal: step back to the previous point
      subst hℓ
      have hR' : R (inv s.1) s.2 (endFrom x q) := (hinv s.1 (endFrom x q) s.2).2 hs
      have hy' : y' = endFrom x q := hfun _ _ _ _ hR hR'
      refine ⟨q, hq, ?_, hy'.symm, ?_⟩
      · unfold Reduced at hpr ⊢
        rw [List.map_append] at hpr
        exact (List.isChain_append.1 hpr).1
      · rw [transport_append, transport_singleton, hh, inv_smul_smul]
    · refine ⟨q ++ [s] ++ [(ℓ, y')], ?_, ?_, ?_, ?_⟩
      · rw [validFrom_append, validFrom_append]
        refine ⟨⟨hq, hs, trivial⟩, ?_⟩
        rw [endFrom_append]
        exact ⟨hR, trivial⟩
      · unfold Reduced at hpr ⊢
        rw [List.map_append, List.isChain_append]
        refine ⟨hpr, by simp, ?_⟩
        intro a ha b hb
        have ha' : a = s.1 := by
          rw [List.map_append] at ha
          simpa using ha.symm
        have hb' : b = ℓ := by simpa using hb.symm
        rw [ha', hb']
        exact hℓ
      · rw [endFrom_append]; rfl
      · rw [transport_append, transport_singleton]

/-- **Labels respect every letter** (Lemma 5, "Labels"; Lemma 6, transport on `Z`).  With no
nonempty reduced return from `O` to `O`, the label of a point is the transport of the label of
its unique old point along its unique reduced trajectory, and the labels of `y` and of
`y' = ℓ y` satisfy `label y' = h ℓ • label y`, i.e. `f (u x) = h_u f(x)`. -/
theorem labels_respect_letters (hinv : ∀ ℓ x y, R (inv ℓ) y x ↔ R ℓ x y)
    (hfun : ∀ ℓ x y y', R ℓ x y → R ℓ x y' → y = y') (hinvol : ∀ ℓ, inv (inv ℓ) = ℓ)
    {O : Set A}
    (noReturn : ∀ y p, p ≠ [] → ValidFrom R y p → Reduced inv p → y ∈ O →
      endFrom y p ∈ O → False)
    (h : L → G) (hh : ∀ ℓ, h (inv ℓ) = (h ℓ)⁻¹) (lab : A → V)
    {x x' : A} {p p' : List (L × A)} (hx : x ∈ O) (hx' : x' ∈ O)
    (hp : ValidFrom R x p) (hp' : ValidFrom R x' p') (hpr : Reduced inv p)
    (hpr' : Reduced inv p') {ℓ : L} (hR : R ℓ (endFrom x p) (endFrom x' p')) :
    transport h p' (lab x') = h ℓ • transport h p (lab x) := by
  obtain ⟨p'', hv, hr, he, ht⟩ := transport_step hinv hfun h hh (lab x) hp hpr hR
  obtain ⟨rfl, rfl⟩ :=
    reduced_transport_unique hinv hfun hinvol noReturn hx hx' hv hp' hr hpr' he
  exact ht

end Labels

end Erdos910.Transport
