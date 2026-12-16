module

public import UniqueCFT.Conformal.ObservationBoundSignalMoment
public import UniqueCFT.Conformal.ObservationBoundSignal
public import UniqueCFT.Lattice.Observation.CellSupport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact dose in image coordinates and uniform bounds for individual
sites. The support may cut the cell, and the observation strength only
needs to be bounded and measurable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Sampling
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped RealInnerProductSpace

/-- Squared physical signal weight times the inverse volume Jacobian. -/
def imageDose (dose : Point 2 → ℝ) (Δ : ℝ) (b x : Point 2) : ℝ :=
  (dose x * specialDenom b x ^ (-Δ)) ^ 2 * specialDenom b x ^ 3

variable {D : Set (Point 2)} {dose : Point 2 → ℝ}
  {a Δ h R : ℝ} {b : Point 2} {P : Grid a}

theorem CompactDose.imageDose_nonneg (hd : CompactDose D dose)
    (hreg : ∀ x ∈ D, 0 < specialDenom b x) (Δ : ℝ) (x : Point 2) :
    0 ≤ imageDose dose Δ b x := by
  by_cases hx : x ∈ D
  · exact mul_nonneg (sq_nonneg _) (pow_nonneg (hreg x hx).le _)
  · simp [imageDose, hd.outside x hx]

theorem CompactDose.imageDose_bound (hd : CompactDose D dose)
    (hreg : ∀ x ∈ D, 0 < specialDenom b x) (Δ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x, imageDose dose Δ b x ≤ K := by
  let d := specialDenom b
  let W := fun x => (d x ^ (-Δ)) ^ 2 * d x ^ 3
  have hc : Continuous d := by unfold d specialDenom sqLength dotProduct; fun_prop
  have hw : ContinuousOn W D := by
    intro x hx
    exact (((hc.continuousAt.rpow_const (Or.inl (hreg x hx).ne')).pow 2).mul
      (hc.continuousAt.pow 3)).continuousWithinAt
  obtain ⟨K, hK⟩ := hd.compact.exists_bound_of_continuousOn hw
  obtain ⟨C, hC⟩ := hd.bounded
  refine ⟨max 1 (C ^ 2 * K), zero_lt_one.trans_le (le_max_left _ _), fun x => ?_⟩
  by_cases hx : x ∈ D
  · have hm : dose x ^ 2 ≤ C ^ 2 := sq_le_sq.mpr ((hC x).trans (le_abs_self _))
    have hw' : 0 ≤ W x := mul_nonneg (sq_nonneg _) (pow_nonneg (hreg x hx).le _)
    have hl := hK x hx
    rw [Real.norm_of_nonneg hw'] at hl
    rw [imageDose, mul_pow, mul_assoc]
    exact (mul_le_mul hm hl hw' (sq_nonneg C)).trans (le_max_right _ _)
  · simp only [imageDose, hd.outside x hx, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact zero_le_one.trans (le_max_left _ _)

variable {ν : CriticalState} {p : NormalizationTest} {S : Finset Site}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L : E →ₗᵢ[ℝ] ProfileSpace} {u : ↥S → E}

theorem SignalVectors.norm_sq_eq_imageDose (hu : SignalVectors ν p P dose Δ h L u)
    (hd : CompactDose D dose) (hreg : ∀ x ∈ D, 0 < specialDenom (timeParameter h) x)
    (z : ↥S) :
    ‖u z‖ ^ 2 = (normalization ν p a)⁻¹ ^ 2 *
      ∫ y in specialDomain (-(timeParameter h)) ∩ {y | P.site y = z.val},
        imageDose dose Δ (timeParameter h) (specialMap (-(timeParameter h)) y) := by
  let U := {y | P.site y = z.val}
  let b := timeParameter h
  let W := imageDose dose Δ b
  let g := U.indicator (fun _ => (1 : ℝ))
  have hm : MeasurableSet U := P.measurable (measurableSet_singleton _)
  have hs (x : Point 2) (hx : x ∉ specialDomain b) :
      siteProfile ν p P dose Δ h z.val x * siteProfile ν p P dose Δ h z.val x = 0 := by
    have hn : x ∉ D := fun hD => hx (hreg x hD)
    simp [siteProfile, hd.outside x hn]
  rw [← real_inner_self_eq_norm_sq, inner_of_profiles (L := L) (hu z) (hu z),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  calc
    _ = (normalization ν p a)⁻¹ ^ 2 *
        ∫ x in specialDomain b, W x * specialDenom b x ^ (-(3 : ℝ)) * g (specialMap b x) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (measurableSet_specialDomain b) fun x hx => ?_
      change 0 < specialDenom b x at hx
      have hpow : specialDenom b x ^ (3 : ℝ) = specialDenom b x ^ 3 := by
        simpa only [Nat.cast_ofNat] using Real.rpow_natCast (specialDenom b x) 3
      simp only [siteProfile, W, imageDose, g, Set.indicator, U, Set.mem_ofPred_eq,
        show timeParameter h = b from rfl, Real.rpow_neg hx.le, hpow]
      by_cases he : P.site (specialMap b x) = z.val
      · simp only [he, ite_true, mul_one]
        field_simp
      · simp [he]
    _ = _ := by
      rw [integral_specialMap]
      congr 1
      have he (y : Point 2) : W (specialMap (-b) y) * specialDenom (-b) y ^ ((3 : ℝ) - 3) * g y =
          U.indicator (fun y => W (specialMap (-b) y)) y := by
        by_cases hy : y ∈ U <;> simp [g, hy]
      simp only [he, setIntegral_indicator hm]
      rfl

theorem SignalVectors.norm_sq_le_volume (hu : SignalVectors ν p P dose Δ h L u)
    (hd : CompactDose D dose) (hreg : ∀ x ∈ D, 0 < specialDenom (timeParameter h) x)
    {K : ℝ} (hK : 0 ≤ K) (hw : ∀ x, imageDose dose Δ (timeParameter h) x ≤ K)
    (z : ↥S) (hvol : volume {y | P.site y = z.val} ≠ ⊤) :
    ‖u z‖ ^ 2 ≤ (normalization ν p a)⁻¹ ^ 2 *
      (volume.real {y | P.site y = z.val} * K) := by
  rw [hu.norm_sq_eq_imageDose hd hreg z]
  let A := specialDomain (-(timeParameter h)) ∩ {y | P.site y = z.val}
  have h₀ : IsFiniteMeasure (volume.restrict A) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Set.inter_subset_right).trans_lt (lt_top_iff_ne_top.mpr hvol)
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => hd.imageDose_nonneg hreg Δ _)
    (integrable_const (μ := volume.restrict A) K)
    (Eventually.of_forall fun _ => hw _)).trans ?_
  rw [setIntegral_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (measureReal_mono Set.inter_subset_right hvol) hK

end UniqueCFT.Observation.Spin
end
