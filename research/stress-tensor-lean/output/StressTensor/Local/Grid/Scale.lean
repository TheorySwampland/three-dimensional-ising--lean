module

public import StressTensor.Local.Grid.Mask
public import StressTensor.Joint.Spin.Test
public import StressTensor.Magnetic
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.MagneticLimit
import UniqueCFT.Limit.TestChange
import IsingI.Moments
import Mathlib.Tactic.FieldSimp

/-! The coefficient in a normalized grid indicator is asymptotic to
the magnetic field unit.  The variance-probe factor is retained when
using the pre-existing sampled moment estimates. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Grid

open MeasureTheory Filter QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (axialCorrelation)
open scoped Topology

def coefficient (ν : CriticalState) (s : ℕ) : ℝ :=
  Real.sqrt (width s ^ 3) * Sharp.amplitude ν s

def ratio (ν : CriticalState) (p : NormalizationTest) (s : ℕ) : ℝ :=
  coefficient ν s * normalization ν p (mesh s)

theorem coefficient_eq (ν : CriticalState) {s : ℕ} (hs : 0 < s) :
    coefficient ν s = (Real.sqrt (axialCorrelation ν ⌊1 / mesh s⌋₊))⁻¹ := by
  have hp := pow_pos (Nat.cast_pos.mpr hs : (0:ℝ) < s) 3
  unfold coefficient Sharp.amplitude Overlap.varianceScale
  rw [width_eq s hs,mesh_eq s hs,
    one_div,one_div,inv_inv,Real.sqrt_inv,Real.sqrt_mul hp.le,mul_inv,
    mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hp).ne']

variable {ν : CriticalState} {μ : FieldLaw} {z : ℝ → NormalizationFactor}
    {W : WightmanFamily 2} {Δ : ℝ}

theorem coefficient_limit (h : IsMagneticCFTLimit ν z μ W Δ) :
    Tendsto (fun s => coefficient ν s / (z (mesh s) : ℝ)) atTop (𝓝 1) := by
  have ht := ((axial_unit h.1.1 h.2.1.nonzero h.2.2.1).comp mesh_limit).inv₀ one_ne_zero
  rw [inv_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [Function.comp_apply,coefficient_eq ν hs,mul_inv,mul_comm]
  simp only [div_eq_mul_inv]

theorem ratio_limit (h : IsMagneticCFTLimit ν z μ W Δ) (p : NormalizationTest) :
    Tendsto (ratio ν p) atTop (𝓝 (Joint.probeScale μ p)) := by
  have ht := (coefficient_limit h).mul
    ((full_weak_limit_scale h.1.1 h.2.1.nonzero p).2.comp mesh_limit)
  rw [one_mul] at ht
  refine ht.congr fun s => ?_
  rw [Function.comp_apply,← mul_assoc,div_mul_cancel₀ _ (z (mesh s)).property.ne']
  rfl

theorem comparison (h : IsMagneticCFTLimit ν z μ W Δ) (p : NormalizationTest) :
    ∃ η : FieldLaw, IsSubsequentialScalingLimit ν p mesh η ∧
      ∃ K : CorrelationKernel, RepresentsSeparatedMoments η K := by
  obtain ⟨_,K,hK,_⟩ := h.2.2.1
  exact ⟨_,(full_scaling_limit_of_weak h.1.1 h.2.1.nonzero p).isSubsequentialScalingLimit
    vanishes,_,hK.rescale _⟩

theorem variance_pos (ν : CriticalState) (p : NormalizationTest) :
    ∀ᶠ s in atTop, 0 < normalization ν p (mesh s) :=
  IsingI.eventually_normalization_pos ν p vanishes

end StressTensor.Local.Grid
