module

public import UniqueCFT.Conformal.Magnetic.TraceWindow

/-!
# A bounded kernel at positive time separation

Cut off the radial singularity below half the time gap. For positive
layers thinner than that gap this changes no pairing. The cutoff gives
a single bounded continuous majorant independent of the layer widths.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter Set QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {w : Point 2}

def separatedKernel (K : CorrelationKernel) (w : Point 2) (z : Place × Place) (t : ℝ × ℝ) :=
  radial K (max (w 0 / 2) (radius (join t.2 z.2 + w - join t.1 z.1)))

theorem separatedKernel_continuous (hK : RepresentsSeparatedMoments μ K) (hw : 0 < w 0) :
    Continuous (fun x : (Place × Place) × (ℝ × ℝ) => separatedKernel K w x.1 x.2) := by
  have h₁ : Continuous (fun x : (Place × Place) × (ℝ × ℝ) => join x.2.2 x.1.2) :=
    continuous_join.comp ((continuous_snd.comp continuous_snd).prodMk
      (continuous_snd.comp continuous_fst))
  have h₂ : Continuous (fun x : (Place × Place) × (ℝ × ℝ) => join x.2.1 x.1.1) :=
    continuous_join.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.comp continuous_fst))
  exact (radial_smooth hK).continuousOn.comp_continuous
    (continuous_const.max ((show Continuous radius by unfold radius; fun_prop).comp
      ((h₁.add continuous_const).sub h₂))) fun _ => (half_pos hw).trans_le (le_max_left _ _)

theorem separatedKernel_bound (hμ : IsSubsequentialScalingLimit ν q a μ)
    (hK : RepresentsSeparatedMoments μ K) (hw : 0 < w 0) (z : Place × Place) (t : ℝ × ℝ) :
    |separatedKernel K w z t| ≤ radial K (w 0 / 2) := by
  unfold separatedKernel
  have hp := half_pos hw
  have h := hp.trans_le (le_max_left _ (radius (join t.2 z.2 + w - join t.1 z.1)))
  rw [abs_of_nonneg (radial_nonneg hμ hK h)]
  exact TwoPoint.radial_antitone hμ hK hp h (le_max_left _ _)

theorem separatedKernel_apply (K : CorrelationKernel) (w : Point 2) (z : Place × Place)
    {t : ℝ × ℝ} (ht : t.1 ≤ w 0 / 2) (hs : 0 ≤ t.2) :
    separatedKernel K w z t = radial K (radius (join t.2 z.2 + w - join t.1 z.1)) := by
  refine congrArg (radial K) (max_eq_right ?_)
  refine le_trans ?_ (norm_le_euclidean_radius _)
  refine le_trans ?_ (norm_le_pi_norm _ 0)
  rw [Real.norm_eq_abs, Pi.sub_apply, Pi.add_apply, join_zero, join_zero]
  exact le_trans (by linarith only [ht,hs]) (le_abs_self _)

def spatialWeight (u v : trials) (z : Place × Place) := u.val z.1 * v.val z.2

theorem spatialWeight_continuous (u v : trials) : Continuous (spatialWeight u v) :=
  (u.property.1.continuous.comp continuous_fst).mul (v.property.1.continuous.comp continuous_snd)

theorem trial_integrable (u : trials) : Integrable u.val :=
  u.property.1.continuous.integrable_of_hasCompactSupport u.property.2

theorem spatialWeight_integrable (u v : trials) : Integrable (spatialWeight u v) :=
  (trial_integrable u).mul_prod (trial_integrable v)

theorem separatedKernel_continuous_right (hK : RepresentsSeparatedMoments μ K)
    (hw : 0 < w 0) (z : Place × Place) : Continuous (separatedKernel K w z) := by
  have hm : Continuous (fun t : ℝ × ℝ => (z,t)) := continuous_const.prodMk continuous_id
  have hc := (separatedKernel_continuous hK hw).comp hm
  simp only [Function.comp_def] at hc
  exact hc

namespace Profile

variable (P : Profile)

def separatedTerm (K : CorrelationKernel) (w : Point 2) (u v : trials) (i : ℕ × ℕ)
    (x : (Place × Place) × (ℝ × ℝ)) :=
  P.weight i x.2 * (spatialWeight u v x.1 * separatedKernel K w x.1 x.2)

theorem separated_bound (hμ : IsSubsequentialScalingLimit ν q a μ)
    (hK : RepresentsSeparatedMoments μ K) (hw : 0 < w 0)
    (u v : trials) (z : Place × Place) (t : ℝ × ℝ) :
    |spatialWeight u v z * separatedKernel K w z t| ≤
      |spatialWeight u v z| * radial K (w 0 / 2) := by
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (separatedKernel_bound hμ hK hw z t) (abs_nonneg _)

theorem separated_limit (hμ : IsSubsequentialScalingLimit ν q a μ)
    (hK : RepresentsSeparatedMoments μ K) (hw : 0 < w 0) (u v : trials) :
    Tendsto (fun i => ∫ x, P.separatedTerm K w u v i x) atTop
      (𝓝 (∫ z, spatialWeight u v z * separatedKernel K w z 0)) := by
  have hc := separatedKernel_continuous hK hw
  have hi := (spatialWeight_integrable u v).abs.mul_const (radial K (w 0 / 2))
  have ht (i : ℕ × ℕ) : Integrable (P.separatedTerm K w u v i)
      ((volume : Measure (Place × Place)).prod volume) := by
    have hm : Continuous (P.separatedTerm K w u v i) :=
      ((P.continuous_weight i).comp continuous_snd).mul
        (((spatialWeight_continuous u v).comp continuous_fst).mul hc)
    refine (hi.mul_prod (P.integrable_weight i)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [separatedTerm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (P.nonneg_weight _ _), mul_comm]
    exact mul_le_mul_of_nonneg_right (separated_bound hμ hK hw u v x.1 x.2) (P.nonneg_weight _ _)
  have he (i : ℕ × ℕ) : (∫ x, P.separatedTerm K w u v i x) =
      ∫ z, ∫ t, P.weight i t * (spatialWeight u v z * separatedKernel K w z t) :=
    integral_prod _ (ht i)
  simp_rw [he]
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun i => (ht i).integral_prod_left.aestronglyMeasurable) ?_ hi ?_
  · refine Eventually.of_forall fun i => Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs]
    exact P.bound_weight i (fun t _ => separated_bound hμ hK hw u v z t)
  · refine Eventually.of_forall fun z => P.average ?_ (separated_bound hμ hK hw u v z)
    exact continuous_const.mul (separatedKernel_continuous_right hK hw z)

end Profile
end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
