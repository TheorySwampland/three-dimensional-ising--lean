module

public import StressTensor.Affine.Translation.Fourth
public import StressTensor.Affine.Translation.Condition

/-! Lift an exterior weight by conditioning on D itself. The halo
in the finite score prior is not visible to this conditional mean. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open MeasureTheory QFTModel.Ising3D
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Entropy (readPattern)
open UniqueCFT.Transfer (record)
open scoped ENNReal

variable {D : Finset Site} {ν : CriticalState} {H : SpinConfiguration → ℝ}

def spinWeight (D : Finset Site) (H : SpinConfiguration → ℝ) (x : Sample D) :=
  record H x.1

theorem spinWeight_measurable (D : Finset Site) (H : SpinConfiguration → ℝ) :
    Measurable (spinWeight D H) := (measurable_of_finite _).comp measurable_fst

theorem spinWeight_lp (ν : CriticalState) (D : Finset Site) (H : SpinConfiguration → ℝ) :
    MemLp (spinWeight D H) 8 (law ν D) := by
  refine MemLp.of_bound (spinWeight_measurable D H).aestronglyMeasurable
    (∑ i : State D, ‖record H i‖) (.of_forall fun x => ?_)
  exact Finset.single_le_sum (f := fun i : State D => ‖record H i‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ x.1)

theorem spinWeight_read (h : SpinLocal D H) (σ : SpinConfiguration) (w : Ward.Noise D) :
    spinWeight D H (readPattern (stencil D) σ,w) = H σ :=
  (h.mono (fun _ hi => mem_stencil D hi)).factor σ

theorem spinWeight_norm (ν : CriticalState) (h : SpinLocal D H) :
    lpNorm (spinWeight D H) 8 (law ν D) = lpNorm H 8 ν.val.toMeasure := by
  have hi := spinWeight_lp ν D H
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hi.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      (h.integrable ν.val).aestronglyMeasurable]
  have hp := hi.integrable_norm_rpow (by norm_num) (by norm_num)
  rw [Ward.law_integral ν D hp]
  simp only [spinWeight_read h, integral_const, probReal_univ, one_smul]

theorem spinWeight_conditional (ν : CriticalState) (D : Finset Site)
    (G : SpinConfiguration → ℝ) :
    lpNorm (spinWeight D (conditional ν D G)) 8 (law ν D) ≤
      lpNorm (conditional ν D (fun σ => |G σ|)) 8 ν.val.toMeasure := by
  rw [← spinWeight_norm ν (conditional_local ν D (fun σ => |G σ|))]
  apply lpNorm_mono_real (spinWeight_lp _ _ _)
  intro x
  rw [Real.norm_eq_abs]
  exact conditional_abs ν D G _

end StressTensor.Affine.Translation
end
