module

public import UniqueCFT.Observation.Entropy
public import UniqueCFT.Observation.Entropy.Interpolation
public import UniqueCFT.Observation.Likelihood.Holder
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The local density estimate implies a Hölder log estimate. Everything
is expressed relative to the same measure, which may include an exterior
record as well as the local Gaussian reference. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The single-input version of the log square condition. The input
density g need not agree with either endpoint of the deformation. -/
structure LogMomentBound (Γ : Measure Ω) (u v g : Ω → ℝ) (E : ℝ) : Prop where
  integrable : Integrable (fun x => g x * (Real.log (v x) - Real.log (u x)) ^ 2) Γ
  integral_le : (∫ x, g x * (Real.log (v x) - Real.log (u x)) ^ 2 ∂Γ) ≤ E ^ 2

/-- Loss in the root mean square when the common raw moment bound is K. -/
def logMomentFactor (δ K : ℝ) : ℝ :=
  (1 - δ)⁻¹ * Real.sqrt ((3 * K / 2) ^ δ)

variable {Γ : Measure Ω} {u v g : Ω → ℝ} {δ K D E E' p : ℝ}

theorem logMomentFactor_nonneg (hδ' : δ < 1) (K : ℝ) : 0 ≤ logMomentFactor δ K :=
  mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hδ'.le)) (Real.sqrt_nonneg _)

theorem LogMomentBound.mono (h : LogMomentBound Γ u v g E) (hE : 0 ≤ E) (hle : E ≤ E') :
    LogMomentBound Γ u v g E' :=
  ⟨h.integrable, h.integral_le.trans (pow_le_pow_left₀ hE hle _)⟩

theorem LogMomentBound.symm (h : LogMomentBound Γ u v g E) :
    LogMomentBound Γ v u g E := by
  constructor
  · simpa only [sub_sq_comm (Real.log (u _)) (Real.log (v _))] using h.integrable
  · simpa only [sub_sq_comm (Real.log (u _)) (Real.log (v _))] using h.integral_le

/-- The two input laws needed for the entropy bound can be handled separately. -/
theorem LogSquareBound.of_moments (hu : LogMomentBound Γ u v u E)
    (hv : LogMomentBound Γ u v v E) : LogSquareBound Γ u v E :=
  ⟨hu.integrable, hv.integrable, hu.integral_le, hv.integral_le⟩

private theorem local_moment_estimate
    (hu : RpowBound Γ u (-(4 * (1 - δ) / δ)) K)
    (hv : RpowBound Γ v (-(4 * (1 - δ) / δ)) K)
    (hg : RpowBound Γ g (2 / δ) K) :
    Integrable (fun x => localMoment δ (u x) (v x) (g x)) Γ ∧
    (∫ x, localMoment δ (u x) (v x) (g x) ∂Γ) ≤ 3 * K / 2 := by
  have hi : Integrable (fun x => g x ^ (2 / δ) + u x ^ (-(4 * (1 - δ) / δ))) Γ :=
    hg.integrable.add hu.integrable
  refine ⟨(hi.add hv.integrable).div_const _, ?_⟩
  unfold localMoment
  rw [integral_div, integral_add hi hv.integrable, integral_add hg.integrable hu.integrable]
  linarith [hu.integral_le, hv.integral_le, hg.integral_le]

/-- A quadratic local change in densities costs exponent 1−δ after taking
the logarithm. No pointwise lower bound on either density is required. -/
theorem LogMomentBound.of_density_change
    (hδ : 0 < δ) (hδ' : δ < 1) (hD : 0 ≤ D)
    (hu : IsDensity Γ u) (hv : IsDensity Γ v) (hg : IsDensity Γ g)
    (hU : RpowBound Γ u (-(4 * (1 - δ) / δ)) K)
    (hV : RpowBound Γ v (-(4 * (1 - δ) / δ)) K)
    (hG : RpowBound Γ g (2 / δ) K)
    (hi : Integrable (fun x => (v x - u x) ^ 2) Γ)
    (hd : (∫ x, (v x - u x) ^ 2 ∂Γ) ≤ D ^ 2) :
    LogMomentBound Γ u v g (logMomentFactor δ K * D ^ (1 - δ)) := by
  have hK := hG.nonneg (hg.positive.mono fun _ hx => hx.le)
  have ha := sub_pos.mpr hδ'
  obtain ⟨hm, hb⟩ := local_moment_estimate hU hV hG
  have hm₀ : ∀ᵐ x ∂Γ, 0 ≤ localMoment δ (u x) (v x) (g x) := by
    filter_upwards [hu.positive, hv.positive, hg.positive] with x hx hy hz using
      localMoment_nonneg δ hx.le hy.le hz.le
  have hi₀ : ∀ᵐ x ∂Γ, 0 ≤ (v x - u x) ^ 2 := Filter.Eventually.of_forall fun _ => sq_nonneg _
  obtain ⟨hj, hc⟩ := integral_geometric_mean ha hδ (sub_add_cancel _ _) hi hm hi₀ hm₀
  have hz := hj.const_mul ((1 - δ)⁻¹ ^ 2)
  have he : ∀ᵐ x ∂Γ, g x * (Real.log (v x) - Real.log (u x)) ^ 2 ≤
      (1 - δ)⁻¹ ^ 2 * (((v x - u x) ^ 2) ^ (1 - δ) * (localMoment δ (u x) (v x) (g x)) ^ δ) := by
    filter_upwards [hu.positive, hv.positive, hg.positive] with x hx hy hw using
      weighted_log_square_le hx hy hw.le hδ hδ'
  have hf := hz.mono_nonneg
    (hg.integrable.aemeasurable.mul
      ((hv.integrable.aemeasurable.log.sub hu.integrable.aemeasurable.log).pow_const 2)
    ).aestronglyMeasurable
    (hg.positive.mono fun _ hx => mul_nonneg hx.le (sq_nonneg _)) he
  refine ⟨hf, (integral_mono_ae hf hz he).trans ?_⟩
  rw [integral_const_mul]
  have hi' := Real.rpow_le_rpow (integral_nonneg_of_ae hi₀) hd ha.le
  have hm' := Real.rpow_le_rpow (integral_nonneg_of_ae hm₀) hb hδ.le
  refine le_trans (mul_le_mul_of_nonneg_left (hc.trans
    (mul_le_mul hi' hm' (Real.rpow_nonneg (integral_nonneg_of_ae hm₀) _)
      (Real.rpow_nonneg (sq_nonneg _) _))) (sq_nonneg _)) ?_
  rw [logMomentFactor, mul_pow, mul_pow, Real.sq_sqrt (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_natCast_mul hD, mul_comm (Nat.cast 2 : ℝ), Real.rpow_mul_natCast hD]
  exact le_of_eq (by ring)

/-- A single sufficiently high positive and negative order works for
all three local densities. This form uses only a probability reference. -/
theorem LogMomentBound.of_high_moments [IsProbabilityMeasure Γ]
    (hδ : 0 < δ) (hδ' : δ < 1) (hp : 4 / δ ≤ p) (hD : 0 ≤ D)
    (hu : IsDensity Γ u) (hv : IsDensity Γ v) (hg : IsDensity Γ g)
    (hU : RpowBound Γ u (-p) K) (hV : RpowBound Γ v (-p) K) (hG : RpowBound Γ g p K)
    (hi : Integrable (fun x => (v x - u x) ^ 2) Γ)
    (hd : (∫ x, (v x - u x) ^ 2 ∂Γ) ≤ D ^ 2) :
    LogMomentBound Γ u v g (logMomentFactor δ (1 + K) * D ^ (1 - δ)) := by
  have ha := sub_pos.mpr hδ'
  have hq : 4 * (1 - δ) / δ ≤ p :=
    (div_le_div_of_nonneg_right (by linarith) hδ.le).trans hp
  have hr : 2 / δ ≤ p := (div_le_div_of_nonneg_right (by norm_num) hδ.le).trans hp
  apply of_density_change hδ hδ' hD hu hv hg _ _ _ hi hd
  · exact hU.weaken_exponent hu.integrable.aemeasurable hu.positive
      (Or.inr ⟨neg_le_neg hq, neg_nonpos.mpr (by positivity)⟩)
  · exact hV.weaken_exponent hv.integrable.aemeasurable hv.positive
      (Or.inr ⟨neg_le_neg hq, neg_nonpos.mpr (by positivity)⟩)
  · exact hG.weaken_exponent hg.integrable.aemeasurable hg.positive (Or.inl ⟨by positivity, hr⟩)

end UniqueCFT.Observation
end
