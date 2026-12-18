module

public import StressTensor.Local.Embed
public import StressTensor.Local.Smooth
public import StressTensor.Local.Product
public import StressTensor.Local.Support.Main
public import StressTensor.Local.Support.Bound
public import StressTensor.Local.Grid.Upper
public import StressTensor.Local.Fourier.Main
public import StressTensor.Local.Fourier.Parity
public import StressTensor.Affine.Norm.Main
import Mathlib.Tactic.Positivity

/-! Actual physical modes on a fixed relative cube, under the magnetic
witness of the challenge. Their qualitative limits are uniform in the
sense that every fixed physical frequency can be tested. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open Filter MeasureTheory ProbabilityTheory QFTModel.Ising3D QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT.Observation UniqueCFT.Observation.Mixture
open StressTensor.Affine (prior signal strength velocity)
open Grid (Box siteLift Physical)
open scoped Topology RealInnerProductSpace

abbrev Noise (s M : ℕ) := Affine.Space (Box s M)

def full (ν : CriticalState) (M s : ℕ) : Noise s M → ℝ :=
  density (prior ν (Box s M)) (signal (Box s M) (strength ν s))

def tangent (ν : CriticalState) (M : ℕ) (A : Tensor) (γ : ℝ) (s : ℕ) : Noise s M → ℝ :=
  Affine.score ν (Box s M) (strength ν s) (velocity A 0) (fun _ => γ)

def model (ν : CriticalState) (M s : ℕ) : Measure (Noise s M) :=
  densityMeasure (stdGaussian _) (full ν M s)

theorem full_density (ν : CriticalState) (M s : ℕ) :
    IsDensity (stdGaussian _) (full ν M s) :=
  isDensity _ _ (Affine.prior_nonneg ν _) (Affine.prior_total ν _)

theorem full_positive (ν : CriticalState) (M s : ℕ) (y : Noise s M) : 0 < full ν M s y :=
  density_pos _ _ (Affine.prior_nonneg ν _) (Affine.prior_total ν _) _

theorem full_continuous (ν : CriticalState) (M s : ℕ) : Continuous (full ν M s) := by
  unfold full density Gaussian.kernel
  fun_prop

theorem full_l2 (ν : CriticalState) (M : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ s in atTop, L2Bound (stdGaussian _) (full ν M s) B := by
  obtain ⟨C,hC,h⟩ := Grid.full_moments.{0} ν M (β := 2) (by norm_num)
  refine ⟨Real.sqrt C,Real.sqrt_pos.mpr hC,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with s hs
  have ht : RpowBound (stdGaussian _) (full ν M s) ((1*2:ℕ) : ℝ) C := by
    rw [show ((1*2:ℕ) : ℝ) = 2 by norm_num]; exact
      (h s hs (LinearIsometry.id (R := ℝ) (E := Noise s M))).1
  simpa only [pow_one] using l2_moment (full_continuous ν M s).measurable ht

def TrueControl (ν : CriticalState) (M : ℕ) (A : Tensor) (γ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in atTop, L2Bound (model ν M s) (tangent ν M A γ s) C

def PureControl (ν : CriticalState) (M : ℕ) (A : Tensor) (γ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in atTop, L2Bound (stdGaussian _) (tangent ν M A γ s) C

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
  {R : WightmanFamily 2} {Δ : ℝ} {M : ℕ} {A : Tensor} {γ : ℝ}

theorem true_control (ν : CriticalState) (hM : 0 < M) (A : Tensor) : TrueControl ν M A 0 :=
  Support.true_bound (Affine.Norm.global_bound ν (by norm_num)) hM A

theorem pure_control (ν : CriticalState) (hM : 0 < M) (A : Tensor) : PureControl ν M A 0 :=
  Support.gaussian_bound (Affine.Norm.global_bound ν (by norm_num)) hM A

theorem mode_affine (ν : CriticalState) (M s : ℕ) (A : Tensor) (γ a : ℝ) (v : Noise s M) :
    mode (model ν M s) (tangent ν M A γ s) a v =
      Real.cos a * (∫ y, tangent ν M A γ s y * Real.cos ⟪y,v⟫ ∂model ν M s) := by
  have : IsProbabilityMeasure (model ν M s) := (full_density ν M s).isProbabilityMeasure
  have hm : MemLp (tangent ν M A γ s) 2 (model ν M s) :=
    score_memLp _ _ _ (Affine.prior_nonneg ν _) (Affine.prior_total ν _)
  have hi (F : ℝ → ℝ) (hf : Continuous F) (hb : ∀ x, |F x| ≤ 1) (c : ℝ) :
      Integrable (fun y => c * (tangent ν M A γ s y * F ⟪y,v⟫)) (model ν M s) := by
    have hv : MemLp (fun y => F ⟪y,v⟫) 2 (model ν M s) := MemLp.of_bound
      (by fun_prop) 1 (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb _)
    exact (hm.integrable_mul hv).const_mul _
  have he (y) : tangent ν M A γ s y * Real.cos (a + ⟪y,v⟫) =
      Real.cos a * (tangent ν M A γ s y * Real.cos ⟪y,v⟫) -
      Real.sin a * (tangent ν M A γ s y * Real.sin ⟪y,v⟫) := by
    rw [Real.cos_add]
    ring
  unfold mode
  simp_rw [he]
  rw [integral_sub (hi _ Real.continuous_cos Real.abs_cos_le_one _)
    (hi _ Real.continuous_sin Real.abs_sin_le_one _), integral_const_mul,integral_const_mul]
  have hz : (∫ y, tangent ν M A γ s y * Real.sin ⟪y,v⟫ ∂model ν M s) = 0 :=
    Fourier.affine_sin ν _ _ _ _ _
  rw [hz,mul_zero,sub_zero]

/-- Every fixed physical direction can be read from smooth inner modes. -/
theorem physical_limit (h : IsMagneticCFTLimit ν z μ R Δ) (hM : 0 < M)
    (hc : TrueControl ν M A γ) (v : Physical) (a : ℝ) :
    (∃ l : ℝ, Tendsto (fun s => ‖project (siteLift s M) v‖) atTop (𝓝 l)) ∧
      ∃ l : ℝ, Tendsto (fun s => mode (model ν M s) (tangent ν M A γ s)
        a (project (siteLift s M) v)) atTop (𝓝 l) := by
  let I := {φ : RealTest // tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M:ℝ)}}
  let u (i : I) (s : ℕ) := Fourier.sample s M i.val
  have hd (ε : ℝ) (hε : 0 < ε) :
      ∃ i : I, ∀ᶠ s in atTop, dist (project (siteLift s M) v) (u i s) ≤ ε := by
    obtain ⟨φ,hφ,ht⟩ := Support.approx hM v ε hε
    exact ⟨⟨φ,hφ⟩,ht⟩
  obtain ⟨B,hB,hb⟩ := full_l2 ν M
  obtain ⟨C,hC,hc⟩ := hc
  constructor
  · refine norm_limit_of_samples u (fun i => ⟨‖i.val.toLp 2 volume‖, ?_⟩) hd
    simpa only [LinearIsometry.norm_map] using (Fourier.lift_tendsto i.property).norm
  refine mode_limit_of_samples (p := full ν M) (f := tangent ν M A γ) u a hC.le hB.le ?_ ?_ hd
  · exact (hb.and hc).mono fun s hs => ⟨full_density ν M s, hs⟩
  intro i
  refine ⟨_,((Fourier.cos_gain_limit h A γ i.property).const_mul (Real.cos a)).congr fun s => ?_⟩
  exact (mode_affine ν M s A γ a (u i s)).symm

end StressTensor.Local
end
