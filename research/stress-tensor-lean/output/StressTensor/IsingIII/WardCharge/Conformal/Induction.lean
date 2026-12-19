module

public import StressTensor.IsingIII.WardCharge.Conformal.Action
import StressTensor.IsingIII.WardCharge.Conformal.Curve.Main
import StressTensor.IsingIII.WardCharge.Conformal.Exterior
import StressTensor.IsingIII.WardCharge.Conformal.Global.Main
import StressTensor.IsingIII.WardCharge.Conformal.Subtract
import StressTensor.IsingIII.WardCharge.Conformal.Total

/-! Induction on the stress order. Subtract a multiple of a total
cutoff to freeze one stress. Both the integrated charge and the
infinitesimal action of the subtracted term vanish. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology ContDiff

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion} {c : ℝ}

/-- A compact cutoff may take a different constant value at each point.
At a stress of local value a, subtract a times the total cutoff before
using the exterior magnetic pair approximation. -/
theorem local_ward (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hU : UniformFusion Δ T.kernel c) (hc : c ≠ 0) (k : ℕ) :
    LocalWard Δ T.kernel k := by
  induction k with
  | zero => exact magnetic_localWard hT
  | succ k ih =>
    intro m X y hs H g χ hχ hx hy
    obtain ⟨q,x,rfl⟩ := Fin.exists_cons X
    obtain ⟨B,A,rfl⟩ := Fin.exists_cons H
    obtain ⟨a,ha⟩ := hx 0
    rw [Fin.cons_zero] at ha
    obtain ⟨φ,hφ,hφx,hφy,hd,hdx,hdy,hQ,hD⟩ :=
      subtract_total hT.smooth hs hχ hx hy (Fin.cons B A) g Δ a
    have hz : ((χ - a • φ : RealTest) : Point 2 → ℝ) =ᶠ[𝓝 q] fun _ => 0 := by
      have hp : (φ : Point 2 → ℝ) =ᶠ[𝓝 q] fun _ => 1 := hφx 0
      filter_upwards [ha,hp] with u hu hv
      change χ u - a * φ u = 0
      rw [hu,hv,mul_one,sub_self]
    have h := exterior_ward hT hU hc ih hs hd hz hdx.tail hdy A B g
    have ht := total_zero hT hU hc hs hφ hφx hφy (Fin.cons B A) g
    have hg := globalAction_zero hT.smooth hs (has_orbit hT.primary hs (Fin.cons B A) g)
    rw [hQ, hD, ht, hg, mul_zero, sub_zero, sub_zero] at h
    exact h

end StressTensor.IsingIII.WardCharge.Conformal
end
