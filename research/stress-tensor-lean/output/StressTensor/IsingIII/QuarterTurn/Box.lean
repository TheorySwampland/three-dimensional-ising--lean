module

public import StressTensor.IsingIII.QuarterTurn.Magnetic
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Box.Reflection
import UniqueCFT.Conformal.Radial.Strong

/-! The same open box works at every contraction. The Euclidean
rotation acts on the inverted chart and its scale agrees with the
scale of the reflected input to the double-cone chart. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.QuarterTurn

open Filter UniqueCFT
open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace
open UniqueCFT.GNS.Spectrum
open StressTensor.IsingIII.OPE.Buffered
open StressTensor.IsingIII.RadialSpin.Intrinsic
open StressTensor.IsingIII.DoubleCone (k euclideanScale)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}
variable {n : ℕ} {Y : Config 2 n} {r : ℝ}

theorem scaled_injective (hY : Y ∈ RadialSpin.Intrinsic.box n) (hr : 0 < r) :
    Function.Injective (fun i => r⁻¹ • Y i) :=
  (smul_right_injective (Point 2) (inv_ne_zero hr.ne')).comp (box_injective hY)

theorem scaled_outside (hY : Y ∈ RadialSpin.Intrinsic.box n) (hr : 0 < r) (hr' : r ≤ 1) (i : Fin n) :
    1 < radius (r⁻¹ • Y i) := by
  rw [Radial.radius_scale (inv_pos.mpr hr)]
  exact (box_radius hY i).trans_le (le_mul_of_one_le_left
    (zero_le_one.trans (box_radius hY i).le) ((one_le_inv₀ hr).mpr hr'))

theorem turn_box (hY : Y ∈ RadialSpin.Intrinsic.box n) (hr : 0 < r) (hr' : r ≤ 1) :
    turn ∘ (fun i => k (Kelvin.inv (r⁻¹ • Y i))) =
      DoubleCone.h ∘ (fun i => Wick.timeMirror.motion (r⁻¹ • Y i)) := by
  funext i
  have ho := scaled_outside hY hr hr' i
  refine turn_kj (z := r⁻¹ • Y i) ?_ ?_
  · intro he
    rw [he] at ho
    simp [radius] at ho
    exact (not_lt.mpr zero_le_one) ho
  · intro he
    rw [he, DoubleCone.radius_ex] at ho
    exact lt_irrefl _ ho

theorem reflected_ordered (hY : Y ∈ RadialSpin.Intrinsic.box n) (hr : 0 < r) (hr' : r ≤ 1) :
    Magnetic.Ordered (DoubleCone.h ∘ (fun i => Wick.timeMirror.motion (r⁻¹ • Y i))) := by
  rw [← turn_box hY hr hr']
  exact box_kj_space hY hr hr'

variable (h : IsMagneticCFTLimit ν z μ R Δ)

include h

/-- Matched point words with their common physical normalization. -/
theorem box_vector (hY : Y ∈ RadialSpin.Intrinsic.box n) (hr : 0 < r) (hr' : r ≤ 1) :
    E R ((∏ i, euclideanScale (r⁻¹ • Y i) ^ Δ) •
        Magnetic.vector h (fun i => k (Kelvin.inv (r⁻¹ • Y i))))
      ((∏ i, euclideanScale (Wick.timeMirror.motion (r⁻¹ • Y i)) ^ Δ) •
        Magnetic.vector h (DoubleCone.h ∘ (fun i => Wick.timeMirror.motion (r⁻¹ • Y i)))) := by
  have hk : Magnetic.Ordered (fun i => k (Kelvin.inv (r⁻¹ • Y i))) :=
    box_kj_time hY hr hr'
  obtain ⟨hx, hm⟩ := box_kj_space hY hr hr'
  have ht := turn_vector h hk hx hm
  rw [turn_box hY hr hr'] at ht
  simpa only [scale_timeMirror, Complex.coe_smul] using
    Graph.smul ht (↑(∏ i, euclideanScale (r⁻¹ • Y i) ^ Δ) : ℂ)

end StressTensor.IsingIII.QuarterTurn
end
