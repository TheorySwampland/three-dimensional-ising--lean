module

public import StressTensor.IsingIII.Conservation.Contact.Support
public import StressTensor.IsingIII.Conservation.Contact.Patch
public import StressTensor.IsingIII.Conservation.Main

/-! # Finite propagation and rigidity of the planar sum -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation.Lattice

variable {N r : ℕ} [NeZero N] {β : ℝ} {A : Op (Site N)} {a : Site N}

theorem Slice.push_mul (L : Slice N β) (A : Op (Site N)) :
    L.push A * L.T.val = L.T.val * A := by
  rw [Slice.push, mul_assoc, L.T.inv_val, mul_one]

theorem Slice.push_one (L : Slice N β) : L.push 1 = 1 := by
  rw [Slice.push, mul_one, L.T.val_inv]

theorem Slice.push_sum {ι : Type} (L : Slice N β) (s : Finset ι) (f : ι → Op (Site N)) :
    L.push (∑ i ∈ s, f i) = ∑ i ∈ s, L.push (f i) := by
  simp only [Slice.push, Finset.mul_sum, Finset.sum_mul]

theorem Slice.push_smul (L : Slice N β) (c : ℂ) (A : Op (Site N)) :
    L.push (c • A) = c • L.push A := by
  rw [Slice.push, Matrix.mul_smul, Matrix.smul_mul, Slice.push]

theorem Slice.push_U (L : Slice N β) (A : Op (Site N)) :
    L.push A * U β L.h = U β L.h * A := by
  obtain ⟨c, hc, he⟩ := L.scale
  have e := L.push_mul A
  rw [he, Matrix.mul_smul, Matrix.smul_mul] at e
  ext x y
  have eq := congrArg (fun P : Op (Site N) => P x y) e
  simp only [Matrix.smul_apply, smul_eq_mul] at eq
  exact mul_left_cancel₀ hc eq

theorem Slice.push_entry (L : Slice N β) (A : Op (Site N)) (x y : Cfg (Site N)) :
    L.push A x y = ratio β x y * rotate L.h A x y := by
  have e : L.push A * D β = D β * rotate L.h A := by
    have h := congrArg (fun P : Op (Site N) => P * B (-L.h)) (L.push_U A)
    simpa only [U, rotate, mul_assoc, B_mul_neg, mul_one] using h
  have he := congrArg (fun P : Op (Site N) => P x y) e
  simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal] at he
  rw [ratio, mul_sub, Real.exp_sub, Complex.ofReal_div, div_mul_eq_mul_div,
    eq_div_iff (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))]
  exact he

/-- Once a time slice has advanced, only neighbouring sites can have
been added to the support. -/
theorem Slice.push_confined (L : Slice N β) (hN : 1 < N)
    (h : Confined (patch a r) A) : Confined (patch a (r+1)) (L.push A) := by
  intro i hi
  have hq {j : Site N} (hj : j ∈ patch i 1) : Quiet j (rotate L.h A) := by
    apply (quiet_rotate_iff L.field).mpr
    exact h (fun e => hi (patch_trans e (patch_symm hj)))
  have h₀ := hq (patch_self i 1)
  constructor
  · intro x y he
    rw [L.push_entry, h₀.1 x y he, mul_zero]
  intro x y
  rw [L.push_entry, L.push_entry, h₀.2]
  by_cases he : rotate L.h A x y = 0
  · rw [he, mul_zero, mul_zero]
  have same {j : Site N} (hj : j ∈ patch i 1) : x j = y j :=
    by_contra fun e => he ((hq hj).1 x y e)
  obtain ⟨hr, hl, hu, hd⟩ := patch_step i
  rw [ratio_vertical hN (same (patch_self i 1)) (same hr) (same hl) (same hu),
    (link_eq_one_iff L.coupling _ _ _ _).mpr (same hd), one_mul]

theorem local_sum_of_patch {A : Site N → Op (Site N)}
    (h : ∀ a, Confined (patch a r) (A a)) : LocalSum (2*r) (∑ a, A a) := by
  let e := (Fintype.equivFin (Site N)).symm
  exact ⟨Fintype.card (Site N), fun i => ((e i).1 - (r : ZMod N), (e i).2 - (r : ZMod N)),
    fun i => A (e i), fun i => ((h (e i)).mono (patch_box _ _)).supported, (e.sum_comp A).symm⟩

/-- The total charge of a family with uniformly bounded support is scalar
as soon as it is invariant under one layer of time evolution. -/
theorem Slice.plane_scalar (L : Slice N β) (hN : 4 * (2*r + 3) < N)
    {A : Site N → Op (Site N)} (h : ∀ a, Confined (patch a r) (A a))
    (he : L.push (∑ a, A a) = ∑ a, A a) :
    ∃ c : ℂ, ∑ a, A a = c • (1 : Op (Site N)) := by
  apply commuting_scalar hN L.coupling L.field (local_sum_of_patch h)
  have hm := L.push_U (∑ a, A a)
  rw [he] at hm
  exact hm.symm

end StressTensor.IsingIII.Conservation.Lattice
