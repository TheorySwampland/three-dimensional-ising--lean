module

public import UniqueCFT.Lattice.Report.Null.Continuous
public import UniqueCFT.Lattice.Report.Null.Ascent
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.Linarith

/-! Lift the finite-difference property of the real quotient to a
nilpotent extension. Each new leading coefficient of a difference
annihilates the real invisible space because that space lifts. No
separation estimate for products of perturbed densities is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open TensorProduct
open scoped TensorProduct Classical

variable {A S H : Type} [CommRing A] [Algebra ℝ A]
    [AddCommGroup S] [Module ℝ S] [TopologicalSpace S]
    [AddCommGroup H] [Module ℝ H] {N : Submodule ℝ S}
    {T : Module.End ℝ S} {B : Base A}
    {L : A ⊗[ℝ] S →ₗ[A] A ⊗[ℝ] H}

def FiniteDifference (N : Submodule ℝ S) (T : Module.End ℝ S) : Prop :=
  ∀ l : S →ₗ[ℝ] ℝ, Continuous l → (∀ x ∈ N, l x = 0) →
    ∃ k : ℕ, ∀ x, l ((T^k) x) = 0

omit [TopologicalSpace S] in
theorem power_tmul (A : Type) [CommRing A] [Algebra ℝ A] (T : Module.End ℝ S)
    (k : ℕ) (a : A) (x : S) :
    (T.baseChange A ^ k) (a ⊗ₜ[ℝ] x) = a ⊗ₜ[ℝ] ((T^k) x) := by
  induction k with
  | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
  | succ k ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,LinearMap.baseChange_tmul]

theorem ScalarRead.power (hl : ScalarRead L) (ht : Continuous T) (k : ℕ) :
    ScalarRead (L.comp (T.baseChange A ^ k)) := by
  have hc : Continuous (T^k : Module.End ℝ S) := by
    induction k with
    | zero => rw [pow_zero]; exact continuous_id
    | succ k ih => rw [pow_succ']; exact ht.comp ih
  intro a l
  simp only [LinearMap.comp_apply,power_tmul]
  exact (hl a l).comp hc

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ H]

private theorem FiniteDifference.raise (h : FiniteDifference N T)
    {k : ℕ} (hl : ScalarRead L)
    (hn : ∀ x ∈ N, L (1 ⊗ₜ[ℝ] x) ∈ B.layer _ (k+1)) :
    ∃ m : ℕ, B.Small (k+1) (L.comp (T.baseChange A ^ m)) := by
  let Y := (B.layer (A ⊗[ℝ] H) (k+1)).restrictScalars ℝ
  let b := Module.finBasis ℝ ((A ⊗[ℝ] H) ⧸ Y)
  let f := fun i => (b.coord i).comp Y.mkQ
  let g : S →ₗ[ℝ] A ⊗[ℝ] H := (LinearMap.liftBaseChangeEquiv A).symm L
  have he (i) (x : S) (hx : x ∈ N) : ((f i).comp g) x = 0 := by
    have hu : Y.mkQ (g x) = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr (hn x hx)
    change (b.coord i) (Y.mkQ (g x)) = 0
    rw [hu,map_zero]
  choose m hm using fun i => h ((f i).comp g) (hl 1 (f i)) (he i)
  let d := ∑ i, m i
  have hv (x : S) : L (1 ⊗ₜ[ℝ] ((T^d) x)) ∈ B.layer _ (k+1) := by
    change g ((T^d) x) ∈ Y
    apply (Submodule.Quotient.mk_eq_zero Y).mp
    apply b.ext_elem
    intro i
    rw [map_zero,Finsupp.zero_apply]
    have hi : m i ≤ d := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have hu := hm i ((T^(d-m i)) x)
    rw [← mul_apply_eq_comp,← pow_add,Nat.add_sub_of_le hi] at hu
    exact hu
  refine ⟨d,?_⟩
  intro y
  induction y using TensorProduct.inductionOn with
  | tmul a x =>
    rw [LinearMap.comp_apply,power_tmul,
      show a ⊗ₜ[ℝ] ((T^d) x) = a • ((1:A) ⊗ₜ[ℝ] ((T^d) x)) by
        rw [smul_tmul',smul_eq_mul,mul_one],map_smul]
    exact (B.layer _ _).smul_mem a (hv x)
  | add x y hx hy =>
    rw [map_add]
    exact (B.layer _ _).add_mem hx hy

theorem FiniteDifference.lift (h : FiniteDifference N T) (ht : Continuous T)
    {M : Submodule A (A ⊗[ℝ] S)}
    (hN : ∀ x ∈ N, ∃ y ∈ M, y - (1:A) ⊗ₜ[ℝ] x ∈ B.layer _ 1)
    (hM : ∀ x ∈ M, T.baseChange A x ∈ M)
    (hl : ScalarRead L) (hm : ∀ y ∈ M, L y = 0) :
    ∃ k : ℕ, ∀ x, L ((T.baseChange A ^ k) x) = 0 := by
  have hp (j : ℕ) (y) (hy : y ∈ M) : (T.baseChange A ^ j) y ∈ M := by
    induction j with
    | zero => rw [pow_zero,one_apply_eq_self]; exact hy
    | succ j ih => rw [pow_succ',mul_apply_eq_comp]; exact hM _ ih
  have hu (j : ℕ) : ∃ k : ℕ, B.Small j (L.comp (T.baseChange A ^ k)) := by
    induction j with
    | zero =>
      refine ⟨0,fun x => ?_⟩
      rw [B.layer_zero]
      exact Submodule.mem_top
    | succ j ih =>
      obtain ⟨k,hk⟩ := ih
      have hn (x) (hx : x ∈ N) :
          (L.comp (T.baseChange A ^ k)) (1 ⊗ₜ[ℝ] x) ∈ B.layer _ (j+1) := by
        obtain ⟨y,hy,he⟩ := hN x hx
        have ha := hk.push he
        rw [add_comm 1,map_sub,LinearMap.comp_apply,hm _ (hp k y hy),zero_sub] at ha
        exact (B.layer _ _).neg_mem_iff.mp ha
      obtain ⟨m,h₁⟩ := h.raise (hl.power ht k) hn
      refine ⟨k+m,?_⟩
      rw [pow_add]
      exact h₁
  obtain ⟨k,hk⟩ := hu B.order
  refine ⟨k,fun x => ?_⟩
  exact LinearMap.congr_fun hk.order_eq_zero x

end UniqueCFT.Report.Null
end
