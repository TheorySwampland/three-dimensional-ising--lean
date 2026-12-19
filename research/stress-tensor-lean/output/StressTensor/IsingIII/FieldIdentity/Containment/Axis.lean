module

public import QFTInfra.Foundation.Spacetime
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! # Enclosing compact subsets of the right wedge by diamonds -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.FieldIdentity

open QFTInfra.Foundation

/-- The open double cone with spatial centre and time given by `p`. -/
def diamond (p : Point 2) (r : ℝ) : Set (Point 2) :=
  {x | |(x-p) 0| + Real.sqrt (((x-p) 1)^2 + ((x-p) 2)^2) < r}

/-- A single open diamond lies between a compact subset and the right
wedge. A bound on the spatial square divided by the positive wedge
margin determines how far to move its centre. -/
theorem diamond_in_right {K : Set (Point 2)} (hc : IsCompact K)
    (hk : K ⊆ {x : Point 2 | |x 0| < x 1}) :
    ∃ (p : Point 2) (r : ℝ), 0 < r ∧ K ⊆ diamond p r ∧
      diamond p r ⊆ {x : Point 2 | |x 0| < x 1} := by
  let f : Point 2 → ℝ := fun x => |x 0| + (x 1 ^ 2 + x 2 ^ 2) / (x 1 - |x 0|)
  have hm (x : Point 2) (hx : x ∈ K) : 0 < x 1 - |x 0| := sub_pos.mpr (hk hx)
  have ht : ContinuousOn f K := by
    have g (i : Fin 3) : Continuous (fun x : Point 2 => x i) := continuous_apply i
    exact (g 0).abs.continuousOn.add ((((g 1).pow 2).add ((g 2).pow 2)).continuousOn.div
      ((g 1).sub (g 0).abs).continuousOn (fun x hx => (hm x hx).ne'))
  obtain ⟨C, hC⟩ := (hc.image_of_continuousOn ht).bddAbove
  let r := max C 0 + 1
  have hr : 0 < r := (le_max_right C 0).trans_lt (lt_add_one _)
  let p : Point 2 := Pi.single 1 r
  have hd (x : Point 2) : x ∈ diamond p r ↔
      |x 0| + Real.sqrt ((x 1 - r)^2 + x 2^2) < r := by
    simp [diamond, p]
  refine ⟨p, r, hr, ?_, ?_⟩
  · intro x hx
    have hpos := hm x hx
    have hf : |x 0| + (x 1^2 + x 2^2) / (x 1 - |x 0|) < r :=
      (hC (show f x ∈ f '' K from ⟨x, hx, rfl⟩)).trans_lt
        ((le_max_left C 0).trans_lt (lt_add_one _))
    have hnon := div_nonneg (add_nonneg (sq_nonneg (x 1)) (sq_nonneg (x 2))) hpos.le
    have htime : |x 0| < r := (le_add_of_nonneg_right hnon).trans_lt hf
    have hq := (div_lt_iff₀ hpos).mp ((le_add_of_nonneg_left (abs_nonneg (x 0))).trans_lt hf)
    rw [hd, ← lt_sub_iff_add_lt', Real.sqrt_lt' (sub_pos.mpr htime)]
    linarith only [hq, mul_pos hr hpos, sq_nonneg |x 0|]
  intro x hx
  have hsp : |x 1 - r| ≤ Real.sqrt ((x 1 - r)^2 + x 2^2) :=
    Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  change |x 0| < x 1
  linarith only [(hd x).mp hx, hsp, neg_le_abs (x 1 - r)]

end StressTensor.IsingIII.FieldIdentity
