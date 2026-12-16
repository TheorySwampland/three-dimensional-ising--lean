module

public import UniqueCFT.Lattice.Report.Arc.Differential
public import UniqueCFT.Lattice.Report.Null.Resampling.Normalize
import Mathlib.Tactic.Ring

/-! A real algebra homomorphism preserves the scalar part. The
nilpotent exponential commutes with projection, and its differential
is multiplication by the projected exponential without a boundary
term at the highest retained order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]

theorem residue_project (b : Base A) (c : Base B) (π : A →ₐ[ℝ] B) (x : A) :
    c.residue (π x) = b.residue x := by
  have h : b.residue (x - algebraMap ℝ A (b.residue x)) = 0 := by
    rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]
  have hh := congrArg (fun z => c.residue (π z)) (Resampling.zero_power b h)
  simp only [map_pow,map_zero,map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply] at hh
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hh)

def finiteExp (n : ℕ) (x : A) : A :=
  ∑ k ∈ Finset.range n, (k.factorial : ℝ)⁻¹ • x^k

theorem finiteExp_stable {x : A} {n m : ℕ} (hn : x^n = 0) (h : n ≤ m) :
    finiteExp n x = finiteExp m x := by
  refine Finset.sum_subset (Finset.range_mono h) ?_
  intro j _ hj
  rw [pow_eq_zero_of_le (Nat.le_of_not_gt (mt Finset.mem_range.mpr hj)) hn,smul_zero]

theorem finiteExp_project (b : Base A) (c : Base B) (π : A →ₐ[ℝ] B)
    {x : A} (hx : b.residue x = 0) :
    π (finiteExp b.order x) = finiteExp c.order (π x) := by
  have ha := congrArg π (Resampling.zero_power b hx)
  rw [map_pow,map_zero] at ha
  have hc := Resampling.zero_power c ((residue_project b c π x).trans hx)
  have he : π (finiteExp b.order x) = finiteExp b.order (π x) := by
    simp only [finiteExp,map_sum,map_smul,map_pow]
  exact he.trans ((finiteExp_stable ha (le_max_left _ c.order)).trans
    (finiteExp_stable hc (le_max_right b.order _)).symm)

theorem Differential.dot_finiteExp (D : Differential A B) {x : A} {n : ℕ}
    (hx : x^n = 0) :
    D.dot (finiteExp n x) = D.project (finiteExp n x) * D.dot x := by
  conv_lhs => rw [finiteExp_stable hx (Nat.le_succ n)]
  rw [finiteExp,Finset.sum_range_succ',map_add,pow_zero,map_smul,D.dot_one,smul_zero,
    add_zero,map_sum,finiteExp,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul,D.dot_pow_succ,smul_smul,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
    mul_inv_rev, mul_assoc,inv_mul_cancel₀ (by positivity),mul_one,map_smul,map_pow,
    smul_mul_assoc]

end UniqueCFT.Report.Arc
end
