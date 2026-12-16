module

public import UniqueCFT.Geometry.Polygon.Cycle
public import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reflection about the first arc bisector reverses the polygon's
generating segments. It fixes their common endpoint, so the rounded
body is invariant without an additional translation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Polygon

open Set Real Metric
open scoped ComplexConjugate

def arcUnit (n : ℕ) : Circle := Circle.exp (π - turn n)

def arcReflection (n : ℕ) (z : ℂ) : ℂ := (arcUnit n : ℂ) * conj z

theorem arcReflection_twice (n : ℕ) (z : ℂ) :
    arcReflection n (arcReflection n z) = z := by
  rw [arcReflection, arcReflection, map_mul, starRingEnd_self_apply,
    ← Circle.coe_inv_eq_conj, ← mul_assoc, ← Circle.coe_mul, mul_inv_cancel,
    Circle.coe_one, one_mul]

theorem dist_arcReflection (n : ℕ) (z w : ℂ) :
    dist (arcReflection n z) (arcReflection n w) = dist z w := by
  rw [arcReflection, arcReflection, dist_eq_norm, ← mul_sub, ← map_sub,
    norm_mul, Circle.norm_coe, one_mul, Complex.norm_conj, dist_eq_norm]

theorem arcReflection_edge (n : ℕ) (j : Fin n) :
    arcReflection n (edgeVector n j) = edgeVector n j.rev := by
  have he : j.rev.val + j.val + 1 = n := by rw [Fin.val_rev]; omega
  have hv : (j.rev:ℝ) + j + 1 = n := by exact_mod_cast he
  have hu : π - turn n + -((j:ℝ) * turn n) = (j.rev:ℝ) * turn n := by
    have hn := turn_mul ((Nat.zero_le j.val).trans_lt j.isLt)
    linarith only [hn,congrArg (fun a => a * turn n) hv]
  rw [arcReflection, arcUnit, edge_exp, edge_exp, ← Circle.coe_inv_eq_conj,
    ← Circle.exp_neg, ← Circle.coe_mul, ← Circle.exp_add, hu]

theorem arcReflection_centerMap (n : ℕ) (t : Fin n → ℝ) :
    arcReflection n (centerMap n t) = centerMap n (fun j => t j.rev) := by
  rw [centerMap_apply, centerMap_apply]
  conv_rhs => rw [← Equiv.sum_comp Fin.revPerm]
  rw [arcReflection, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.revPerm_apply, Fin.rev_rev, Complex.real_smul, map_mul, Complex.conj_ofReal,
    Complex.real_smul, mul_left_comm]
  exact congrArg ((t j : ℂ) * ·) (arcReflection_edge n j)

theorem arcReflection_core {n : ℕ} {l : ℝ} {z : ℂ} (hz : z ∈ core n l) :
    arcReflection n z ∈ core n l := by
  obtain ⟨t,ht,rfl⟩ := hz
  exact ⟨_, ⟨fun j => ht.1 j.rev, fun j => ht.2 j.rev⟩, (arcReflection_centerMap n t).symm⟩

theorem arcReflection_mem {n : ℕ} {l r : ℝ} {z : ℂ} (hz : z ∈ rounded n l r) :
    arcReflection n z ∈ rounded n l r := by
  obtain ⟨c,hc,hd⟩ := mem_rounded.mp hz
  exact mem_rounded.mpr ⟨_, arcReflection_core hc, (dist_arcReflection n z c).trans_lt hd⟩

theorem mem_arcReflection (n : ℕ) (l r : ℝ) (z : ℂ) :
    arcReflection n z ∈ rounded n l r ↔ z ∈ rounded n l r :=
  ⟨fun hz => by simpa only [arcReflection_twice] using arcReflection_mem hz,
    arcReflection_mem⟩

theorem arcReflection_normal (n : ℕ) (r θ : ℝ) :
    arcReflection n (asComplex (r • normal θ)) = asComplex (r • normal (turn n - θ)) := by
  apply Complex.ext <;>
    simp only [arcReflection, arcUnit, Circle.coe_exp, Complex.mul_re, Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.conj_re,
      Complex.conj_im, asComplex, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, normal,
      sin_pi, cos_pi, sin_sub, cos_sub] <;> ring

end UniqueCFT.Geometry.Polygon
end
