module

public import StressTensor.IsingIII.Collision.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv

/-! Real derivatives contracted with repeated copies of one complex direction. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.EvenOrder

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Contract a real derivative with one complex direction, written in
terms of three fixed real vectors in the argument space. -/
def jet (m : ℕ) (f : E → ℝ) (b : Fin 3 → E) (z : Fin 3 → ℂ) (x : E) : ℂ :=
  ∑ I : Fin m → Fin 3, (∏ i, z (I i)) *
    (iteratedFDeriv ℝ m f x (fun i => b (I i)) : ℂ)

theorem jet_zero (f : E → ℝ) (b : Fin 3 → E) (z : Fin 3 → ℂ) (x : E) :
    jet 0 f b z x = f x := by
  simp [jet]

/-- The contraction of one higher derivative consists of the three
directional derivatives of the previous contraction. -/
theorem jet_succ {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ ∞ f x) (m : ℕ)
    (b : Fin 3 → E) (z : Fin 3 → ℂ) :
    jet (m + 1) f b z x =
      ∑ j, z j * deriv (fun t : ℝ => jet m f b z (x + t • b j)) 0 := by
  have hd := (hf.of_le (show (↑(m + 1) : ℕ∞ω) ≤ ∞ by simp)).differentiableAt_iteratedFDeriv
    (Nat.cast_lt.mpr m.lt_succ_self)
  unfold jet
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) => Fin 3)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp : HasDerivAt (fun t : ℝ => x + t • b j) (b j) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (b j)).const_add x
  have hI (I : Fin m → Fin 3) :
      HasDerivAt (fun t : ℝ => (∏ i, z (I i)) *
        (iteratedFDeriv ℝ m f (x + t • b j) (fun i => b (I i)) : ℂ))
       ((∏ i, z (I i)) *
        (fderiv ℝ (fun y => iteratedFDeriv ℝ m f y (fun i => b (I i))) x (b j) : ℂ)) 0 := by
    have he' := (hd.continuousMultilinear_apply_const (fun i => b (I i))).hasFDerivAt
    rw [show x = x + (0 : ℝ) • b j by simp] at he'
    have hc := he'.comp_hasDerivAt 0 hp
    simp only [zero_smul, add_zero, Function.comp_def] at hc
    exact hc.ofReal_comp.const_mul _
  rw [(HasDerivAt.fun_sum (u := Finset.univ) (fun I _ => hI I)).deriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    hd.iteratedFDeriv_succ_apply_left', Fin.tail_def, mul_assoc]

end StressTensor.IsingIII.Collision.EvenOrder
end
