module

public import StressTensor.Primary.Basic

/-! Covariance at a fixed number of stress insertions. The magnetic arity
is free, so the induction step can take two further magnetic insertions. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary

open Filter Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.TwoPoint
open StressTensor.Conservation
open UniqueCFT (radius_sq_eq_dotProduct radius_pos_of_ne)
open UniqueCFT.Kelvin (inv inv_bijective inv_eq_zero inv_inv)
open scoped Topology

variable {k m : ℕ} {Δ c : ℝ} {K : MixedKernel} {x : Config 2 k} {y : Config 2 m}
    {p e f : Point 2} {r : ℝ} {Q : Tensor}

def factor (Δ : ℝ) (k m : ℕ) (r : ℝ) : ℝ := r ^ (-(3 * (k : ℝ) + (m : ℝ) * Δ))

def jac (Δ : ℝ) (x : Config 2 k) (y : Config 2 m) : ℝ :=
  (∏ i, radius (x i) ^ 6) * (∏ j, radius (y j) ^ (2 * Δ))

def move (Q : Tensor) (v : Point 2) (r : ℝ) (z : Point 2) : Point 2 := r • Q.mulVec z + v

def rotated (x : Config 2 k) (A : Fin k → Tensor) : Fin k → Tensor :=
  fun i => transform (inversionMatrix (x i)) (A i)

def Similar (Δ : ℝ) (K : MixedKernel) (k : ℕ) : Prop :=
  ∀ {m : ℕ} (x : Config 2 k) (y : Config 2 m), IsSeparated x y →
    ∀ (A : Fin k → Tensor) (Q : Tensor) (v : Point 2) (r : ℝ), Q.transpose * Q = 1 → 0 < r →
      K k m (move Q v r ∘ x) (move Q v r ∘ y) (transform Q ∘ A) = factor Δ k m r * K k m x y A

def Inverts (Δ : ℝ) (K : MixedKernel) (k : ℕ) : Prop :=
  ∀ {m : ℕ} (x : Config 2 k) (y : Config 2 m), IsSeparated x y →
    ∀ A : Fin k → Tensor, (∀ i, x i ≠ 0) → (∀ j, y j ≠ 0) →
      K k m (inv ∘ x) (inv ∘ y) (rotated x A) = jac Δ x y * K k m x y A

def Axial (Δ : ℝ) (K : MixedKernel) (k : ℕ) : Prop :=
  ∀ {m : ℕ} (x : Config 2 k) (y : Config 2 m) (p : Point 2),
    IsSeparated (Fin.cons p x) y → p ≠ 0 → (∀ i, x i ≠ 0) → (∀ j, y j ≠ 0) →
    ∀ (A : Fin k → Tensor) (e : Point 2), radius e = 1 →
    ((∃ s : ℝ, p = s • e) ∨ p ⬝ᵥ e = 0) →
      head K (inv ∘ x) (inv ∘ y) (rotated x A) (inv p) (vecMulVec e e) =
        radius p ^ 6 * jac Δ x y * head K x y A p (vecMulVec e e)

theorem move_injective (hQ : Q.transpose * Q = 1) (v : Point 2) (hr : 0 < r) :
    Function.Injective (move Q v r) := by
  intro x y h
  have e := smul_right_injective (Point 2) hr.ne' (add_right_cancel h)
  have t := congrArg (fun z => Q.transpose.mulVec z) e
  simpa only [mulVec_mulVec, hQ, one_mulVec] using t

theorem separated_map (hs : IsSeparated x y) {g : Point 2 → Point 2}
    (hg : Function.Injective g) : IsSeparated (g ∘ x) (g ∘ y) := by
  obtain ⟨hx, hy, ht⟩ := separated_iff.mp hs
  exact separated_iff.mpr ⟨hg.comp hx, hg.comp hy, fun i j => hg.ne (ht i j)⟩

theorem factor_succ (Δ : ℝ) (k m : ℕ) (hr : 0 < r) :
    factor Δ (k+1) m r = factor Δ k m r / r^3 := by
  unfold factor
  rw [show -(3 * ((k+1 : ℕ) : ℝ) + m * Δ) = -(3 * (k : ℝ) + m * Δ) - ((3:ℕ) : ℝ)
      by push_cast; ring, Real.rpow_sub hr, Real.rpow_natCast]

theorem factor_pair (Δ : ℝ) (k m : ℕ) (hr : 0 < r) :
    factor Δ k (m+2) r = factor Δ k m r / r^(2*Δ) := by
  unfold factor
  rw [show -(3 * (k : ℝ) + ((m+2 : ℕ) : ℝ) * Δ) = -(3 * (k : ℝ) + m * Δ) - 2 * Δ
      by push_cast; ring, Real.rpow_sub hr]

theorem jac_cons (Δ : ℝ) (p : Point 2) (x : Config 2 k) (y : Config 2 m) :
    jac Δ (Fin.cons p x) y = radius p ^ 6 * jac Δ x y := by
  simp only [jac, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]

theorem rotated_cons (p : Point 2) (x : Config 2 k) (H : Tensor) (A : Fin k → Tensor) :
    rotated (Fin.cons p x) (Fin.cons H A) =
      Fin.cons (transform (inversionMatrix p) H) (rotated x A) := by
  funext i
  cases i using Fin.cases <;> simp [rotated]

theorem Similar.translate (ht : Similar Δ K k) (hs : IsSeparated x y)
    (A : Fin k → Tensor) (v : Point 2) :
    K k m (fun i => x i + v) (fun j => y j + v) A = K k m x y A := by
  simpa only [Function.comp_def, move, one_mulVec, one_smul, transform_id, factor,
    Real.one_rpow, one_mul] using ht x y hs A 1 v 1 (by simp) one_pos

theorem zero_covariance (hm : IsConformallyCovariant Δ (magneticKernel K)) :
    Similar Δ K 0 ∧ Inverts Δ K 0 := by
  constructor
  · intro m x y hs A Q v r hQ hr
    have h := (hm m y (separated_iff.mp hs).2.1).1 Q v r hQ hr
    have hx : x = Fin.elim0 := Subsingleton.elim _ _
    have ha : A = Fin.elim0 := Subsingleton.elim _ _
    rw [show move Q v r ∘ x = Fin.elim0 from Subsingleton.elim _ _,
      show transform Q ∘ A = Fin.elim0 from Subsingleton.elim _ _, hx, ha]
    simpa only [magneticKernel, move, Function.comp_def, factor, Nat.cast_zero,
      mul_zero, zero_add, neg_mul] using h
  · intro m x y hs A _ hy
    have h := (hm m y (separated_iff.mp hs).2.1).2 hy
    rw [show inv ∘ x = Fin.elim0 from Subsingleton.elim _ _,
      show rotated x A = Fin.elim0 from Subsingleton.elim _ _,
      show x = Fin.elim0 from Subsingleton.elim _ _, show A = Fin.elim0 from Subsingleton.elim _ _]
    simpa only [magneticKernel, jac, Fin.prod_univ_zero, one_mul, Function.comp_def, UniqueCFT.Kelvin.inv] using h

end StressTensor.Primary
end
