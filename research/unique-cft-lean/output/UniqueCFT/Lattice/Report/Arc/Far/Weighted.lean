module

public import UniqueCFT.Lattice.Report.Arc.Far.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! A fixed seminorm controls all distances in a two-point reading.
Translation costs affect the required decay order but do not increase
the seminorm order as the desired remainder improves. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped TensorProduct Classical

variable {B H Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup H] [Module ℝ H] {L : Local B Y →ₗ[B] Mark B H}
    {l : Mark B H →ₗ[ℝ] ℝ} {C : ℝ} {p : ℕ}

theorem total_shift_le {x : Site} {r : ℕ} (hx : latticeRadius x ≤ r)
    (p : ℕ) (F : Local B Y) : total p (shiftA B Y x F) ≤
      2*(1+(r:ℝ))^p*total p F := by
  refine (total_shift _ _ _).trans ?_
  have ht := total_nonneg p F
  gcongr

theorem weighted (hc : 0 ≤ C)
    (hb : ∀ F G : Local B Y, |l (L (prod B Y F G))| ≤ C * total p F * total p G)
    {x y : Site} {r k : ℕ} (hx : latticeRadius x ≤ r) (hy : latticeRadius y ≤ r)
    (hk : r ≤ 3*k+2) (m : ℕ) (F G : Local B Y) :
    (1+(r:ℝ))^m * |l (L (prod B Y (shiftA B Y x F) (shiftA B Y y G)))| ≤
      4*C*3^(m+p+p) * ((1+(k:ℝ))^(m+p+p) * total p F * total p G) := by
  have hf := total_nonneg p F
  have hg := total_nonneg p G
  have hr : 1+(r:ℝ) ≤ 3*(1+(k:ℝ)) := by
    have h : (r:ℝ) ≤ 3*k+2 := by exact_mod_cast hk
    linarith
  calc
    _ ≤ (1+(r:ℝ))^m * (C * (2*(1+(r:ℝ))^p * total p F) * (2*(1+(r:ℝ))^p * total p G)) := by
      refine mul_le_mul_of_nonneg_left ((hb _ _).trans ?_) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (total_shift_le hx p F) hc)
        (total_shift_le hy p G) (total_nonneg _ _) (by positivity)
    _ ≤ (3*(1+(k:ℝ)))^m * (C * (2*(3*(1+(k:ℝ)))^p * total p F) *
          (2*(3*(1+(k:ℝ)))^p * total p G)) := by gcongr
    _ = _ := by simp only [pow_add,mul_pow]; ring

end UniqueCFT.Report.Arc.Far
end
