module

public import UniqueCFT.Conformal.Magnetic.TraceLimit
public import UniqueCFT.Conformal.Domain.TraceReading
import Mathlib.Tactic.FieldSimp

/-! Normalized nonnegative spatial windows. Their positive-time lifts
are unit-mass spacetime tests, with independent spatial and temporal
radii. A concrete family has the expected uniform first-moment scale. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter Set Metric QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology

structure UnitTrial (u : trials) (r : ℝ) : Prop where
  pos : 0 < r
  nonneg : ∀ x, 0 ≤ u.val x
  mass : (∫ x, u.val x) = 1
  support : Function.support u.val ⊆ closedBall 0 r

variable {u : trials} {r : ℝ}

theorem UnitTrial.test (hu : UnitTrial u r) (P : Profile) (n : ℕ) :
    IsUnitBumpAt (P.test u n) 0 (max r (HeatField.scale n)) := by
  refine ⟨fun _ => mul_nonneg (P.nonneg _ _) (hu.nonneg _), ?_, ?_⟩
  · have hm := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm _
    rw [← hm.integral_comp']
    change (∫ z : ℝ × Place, P.test u n (join z.1 z.2)) = 1
    simp_rw [P.test_join]
    rw [Measure.volume_eq_prod, integral_prod_mul, P.mass, hu.mass, mul_one]
  · intro x hx
    have hz := mul_ne_zero_iff.mp (show P.ρ n (x 0) * u.val (foot x) ≠ 0 from hx)
    have ht := P.support n (subset_tsupport _ (Function.mem_support.mpr hz.1))
    have hs := mem_closedBall.mp (hu.support (Function.mem_support.mpr hz.2))
    rw [mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left hu.pos.le)).mpr
    intro i
    cases i using Fin.cases
    · rw [Real.norm_eq_abs, abs_of_pos ht.1]
      exact le_max_of_le_right ht.2.le
    · rename_i i
      rw [dist_zero_right] at hs
      exact le_max_of_le_left ((norm_le_pi_norm (foot x) i).trans hs)

theorem UnitTrial.region_subset (hu : UnitTrial u r) :
    region u ⊆ closedBall (0 : ℂ) (2*r) := by
  rintro _ ⟨x,hx,rfl⟩
  have h := mem_closedBall.mp (closure_minimal hu.support isClosed_closedBall hx)
  rw [dist_zero_right] at h
  rw [mem_closedBall, dist_zero_right, two_mul]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [planar, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im,
    Complex.mul_im, mul_one, zero_add]
  exact add_le_add ((norm_le_pi_norm x 0).trans h) ((norm_le_pi_norm x 1).trans h)

def trialBump (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : Place) :=
  ⟨r/2, r, half_pos hr, half_lt_self hr⟩

def standardTrial (r : ℝ) (hr : 0 < r) : trials :=
  ⟨(trialBump r hr).normed volume, (trialBump r hr).contDiff_normed,
    (trialBump r hr).hasCompactSupport_normed⟩

theorem standardTrial_unit (r : ℝ) (hr : 0 < r) : UnitTrial (standardTrial r hr) r := by
  let b := trialBump r hr
  refine ⟨hr,b.nonneg_normed,b.integral_normed,?_⟩
  change Function.support (b.normed volume) ⊆ _
  exact (subset_tsupport _).trans (ContDiffBump.tsupport_normed_eq b).le

theorem standardTrial_placed (r : ℝ) (hr : 0 < r) :
    Placed (standardTrial r hr) 0 r (1 / r^2) := by
  have hu := standardTrial_unit r hr
  refine ⟨hr, ?_, fun x hx => hu.support hx⟩
  intro x
  rw [abs_of_nonneg (hu.nonneg x)]
  let b := trialBump r hr
  have hb := b.normed_le_div_measure_closedBall_rOut (μ := volume) 2
    (by change r ≤ 2*(r/2); linarith) x
  have hv : volume.real (closedBall (0 : Place) r) = (2*r)^2 := by
    rw [measureReal_def, Real.volume_pi_closedBall _ hr.le, ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hd : Module.finrank ℝ Place = 2 := by simp [Place]
  refine hb.trans_eq ?_
  rw [hd, show b.rOut = r from rfl, hv]
  field_simp

variable {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel}

theorem Profile.standardTrial_bound (P : Profile) (hμ : IsSubsequentialScalingLimit ν q a μ)
    (hK : RepresentsSeparatedMoments μ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, ∀ hr : 0 < r,
      ‖P.limit hμ (standardTrial r hr)‖ ≤ C * Real.sqrt (radial K r) := by
  obtain ⟨C,hC,h⟩ := P.local_bound_radial hμ hK
  refine ⟨C,hC,fun r hr => (h (standardTrial_placed r hr)).trans_eq ?_⟩
  rw [mul_assoc C, div_mul_cancel₀ _ (by positivity), mul_one]

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
