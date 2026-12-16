module

public import UniqueCFT.Lattice.Report.Response.Block.Shell
public import UniqueCFT.Lattice.Report.Response.Block.Power
public import UniqueCFT.Lattice.Report.Response.Double
import UniqueCFT.Observation.CellCovariance
import NonGaussianQFT.Fourier.Energy
import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Scale.Ratio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Covariance of an arbitrary local reading with a translate. The near
pairs use only their second moments. Far pairs pay two magnetic arms
and two powers of the relative scale. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response.Block

open MeasureTheory Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable {ν : CriticalState} {L : Functional} {b s m n : ℕ} {z : Site} {F : SpinConfiguration → ℝ}
    {C ζ K M θ : ℝ}

def Axial (ν : CriticalState) (K : ℝ) : Prop :=
  ∀ s m n : ℕ, 0 < s → 0 < m → m ≤ n →
    (m : ℝ)^2 * axialCorrelation ν (s*m) ≤ K * ((n : ℝ)^2 * axialCorrelation ν (s*n))

theorem exists_axial (ν : CriticalState) : ∃ K > 0, Axial ν K := by
  obtain ⟨K,hk,h⟩ := ν.hasEnergyBound.exists_axial_lower ν.selectionMMS
  refine ⟨K,hk,?_⟩
  intro s m n hs hm hn
  have he := h (s*m) (s*n) (Nat.mul_pos hs hm) (Nat.mul_le_mul_left s hn)
  rw [Nat.cast_mul,Nat.cast_mul,mul_pow,mul_pow,mul_assoc,mul_assoc ((s:ℝ)^2),
    mul_left_comm K] at he
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (s:ℝ)^2)).mp he

theorem axial_pos (ν : CriticalState) (s : ℕ) : 0 < axialCorrelation ν s :=
  ν.hasEnergyBound.axial_pos ν.selectionMMS s

theorem near_pair (hf : SpinLocal (box s) F) (hm : 0 < M)
    (he : (∫ σ, F σ ^ 2 ∂ν.val.toMeasure) ≤ M ^ 2) (d : Site) :
    |spinCov ν F (shiftReading d F)| ≤ M ^ 2 := by
  have hu : (∫ σ, (shiftReading d F σ)^2 ∂ν.val.toMeasure) ≤ M^2 :=
    (hf.square.integral_translate ν d).trans_le he
  have h₁ := hf.memLp_two ν.val
  have h₂ := (hf.shift d).memLp_two ν.val
  have hb := Observation.abs_covariance_le_of_sq h₁ h₂ hm hm he hu
  rw [ProbabilityTheory.covariance_eq_sub h₁ h₂, ← sq] at hb
  exact hb

theorem far_pair (h : Principal ν L b C ζ) (hb : 2 ≤ b) (hc : 0 < C)
    (hs : 0 < s) (hm : b ≤ m) (hz : 2*m ≤ latticeRadius z)
    (hf : SpinLocal (box s) F) (hF : L F = 0)
    (hM : 0 < M) (he : (∫ σ, F σ ^ 2 ∂ν.val.toMeasure) ≤ M ^ 2) :
    |spinCov ν F (shiftReading (s • z) F)| * axialCorrelation ν s ≤
      C^2 * ((1/(m : ℝ))^ζ)^2 * axialCorrelation ν (s*m) * M^2 := by
  have hR : b*s ≤ s*m := by rw [mul_comm b]; exact Nat.mul_le_mul_left _ hm
  have hd : 2*(s*m) ≤ latticeRadius (s • z) := by
    rw [Seam.radius_mul,mul_left_comm]
    exact Nat.mul_le_mul_left _ hz
  have hh := h.double hb hc hs hR hd hf hf hF hF
  rw [Nat.cast_mul,← div_div,div_self (by positivity : (s:ℝ) ≠ 0),mul_assoc _ (size ν F),
    ← sq (size ν F)] at hh
  have hu : size ν F ≤ M := Observation.integral_abs_le_of_sq (hf.memLp_two ν.val) hM.le he
  have hv := pow_le_pow_left₀ (size_nonneg ν F) hu 2
  have hn := axial_pos ν s
  apply (mul_le_mul_of_nonneg_right
    (hh.trans (mul_le_mul_of_nonneg_left hv (sq_nonneg _))) hn.le).trans_eq
  rw [mul_pow,mul_pow,div_pow,arm_sq,arm_sq]
  field_simp

def pairConstant (K C : ℝ) (b : ℕ) := K * ((b : ℝ)^2 + 4*C^2)

theorem pairConstant_pos (hk : 0 < K) (hc : 0 < C) (b : ℕ) :
    0 < pairConstant K C b := by unfold pairConstant; positivity

end UniqueCFT.Report.Response.Block
end
