module

public import StressTensor.IsingIII.Conservation.Site

/-! # Sitewise support and commutation with distant diagonal factors -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation.Lattice

variable {ι : Type} [DecidableEq ι] {s t : Set ι} {A C : Op ι}

/-- Sitewise formulation of support, useful for products. -/
def Confined (s : Set ι) (A : Op ι) : Prop :=
  ∀ ⦃i⦄, i ∉ s → Quiet i A

theorem Confined.mono (h : Confined s A) (hst : s ⊆ t) : Confined t A :=
  fun _ hx => h (fun hi => hx (hst hi))

theorem Confined.outside (h : Confined s A) {x y : Cfg ι} (hne : A x y ≠ 0) :
    Set.EqOn x y sᶜ := fun _ hi => by_contra fun e => hne ((h hi).1 x y e)

theorem Confined.sum {α : Type} {f : α → Op ι} {u : Finset α}
    (h : ∀ a ∈ u, Confined s (f a)) : Confined s (∑ a ∈ u, f a) :=
  fun _ hi => Quiet.sum (fun a ha => h a ha hi)

theorem Confined.smul (h : Confined s A) (c : ℂ) : Confined s (c • A) :=
  fun _ hi => (h hi).smul c

variable [Fintype ι]

theorem Confined.mul (h : Confined s A) (hc : Confined s C) : Confined s (A * C) :=
  fun _ hi => (h hi).mul (hc hi)

theorem Confined.supported (h : Confined s A) : Supported s A := by
  constructor
  · intro x y hne
    by_contra he
    exact hne (h.outside he)
  intro x y x' y' hxy' hx'y' hxx' hyy'
  suffices ∀ u : Finset ι, ∀ a b : Cfg ι, Set.EqOn a b sᶜ → Set.EqOn x a s → Set.EqOn y b s →
      (∀ i, i ∉ u → x i = a i ∧ y i = b i) → A x y = A a b from
    this Finset.univ x' y' hx'y' hxx' hyy' (fun _ hi => False.elim (hi (Finset.mem_univ _)))
  intro u
  induction u using Finset.induction_on with
  | empty =>
    intro a b _ _ _ he
    rw [funext (fun i => (he i (Finset.notMem_empty _)).1),
      funext (fun i => (he i (Finset.notMem_empty _)).2)]
  | @insert i u _ ih =>
    intro a b hab hxa hyb he
    by_cases ht : x i = a i ∧ y i = b i
    · apply ih a b hab hxa hyb
      intro j hj
      by_cases e : j = i
      · exact e ▸ ht
      exact he j (by simp [hj, e])
    have hi : i ∉ s := fun hs => ht ⟨hxa hs, hyb hs⟩
    have hxy : x i = y i := hxy' hi
    rw [← (h hi).2 a b]
    apply ih
    · intro j hj
      simp only [flip, hab hj]
    · intro j hj
      rw [flip_other (show j ≠ i from fun e => hi (e ▸ hj))]
      exact hxa hj
    · intro j hj
      rw [flip_other (show j ≠ i from fun e => hi (e ▸ hj))]
      exact hyb hj
    intro j hj
    by_cases e : j = i
    · subst j
      rw [flip_self, flip_self, hab hi, hxy]
      rw [hab hi, hxy, and_self] at ht
      revert ht
      cases y i <;> cases b i <;> simp
    rw [flip_other e, flip_other e]
    exact he j (by simp [e, hj])

theorem confined_one (s : Set ι) : Confined s (1 : Op ι) := by
  intro i _
  rw [quiet_iff]
  simp [br]

theorem confined_diag {f : Cfg ι → ℂ} (hf : ∀ x y, Set.EqOn x y s → f x = f y) :
    Confined s (Matrix.diagonal f) := by
  intro i hi
  constructor
  · intro x y hn
    exact Matrix.diagonal_apply_ne _ (fun e => hn (congrFun e i))
  intro x y
  have hinj := Function.Involutive.injective (flip_flip i)
  simp only [Matrix.diagonal_apply, hinj.eq_iff]
  rw [hf (flip i x) x (fun j hj => flip_other (show j ≠ i from fun e => hi (e ▸ hj)) _)]

theorem Confined.comm_diag (h : Confined s A) {g : Cfg ι → ℂ}
    (hg : ∀ x y, Set.EqOn x y sᶜ → g x = g y) :
    A * Matrix.diagonal g = Matrix.diagonal g * A := by
  ext x y
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases he : A x y = 0
  · rw [he, mul_zero, zero_mul]
  rw [hg _ _ (h.outside he), mul_comm]

end StressTensor.IsingIII.Conservation.Lattice
