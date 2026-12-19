module

public import StressTensor.IsingIII.RealTime.Divergence.Read
public import StressTensor.IsingIII.RadialSpin.Odd.Component.Main

/-! Euclidean operator conservation between any two fixed time cuts.
All tensor entries and their derivatives pass through the same bounded
linear map from the magnetic sphere. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Divergence

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.Radial UniqueCFT.Coupling
open StressTensor.IsingIII.RadialSpin.Odd
open scoped Topology InnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : Source h p ha) (M : Unit.Model μ R p) {l r b ρ : ℝ} {x v : Point 2}

theorem center (i j : Fin 3) (hb : 0 < b) (hle : b ≤ min (x 0 - l) (r - x 0)) :
    value D M l r i j x =
      read M (tangent h p ha) (Probe.scale h p) l r x b (entries D.W i j) := by
  simpa only [sub_self, smul_zero, fieldAt_zero, entries, component] using
    (near M D i j hb hle).eq_of_nhds

theorem symmetric (i j : Fin 3) (hl : l < x 0) (hr : x 0 < r) :
    value D M l r i j x = value D M l r j i x := by
  have hb := lt_min (sub_pos.mpr hl) (sub_pos.mpr hr)
  rw [center D M i j hb le_rfl, center D M j i hb le_rfl, entries_symm D.tensor.symmetric i j]

theorem traceless (hl : l < x 0) (hr : x 0 < r) :
    (∑ i, value D M l r i i x) = 0 := by
  have hb := lt_min (sub_pos.mpr hl) (sub_pos.mpr hr)
  simp_rw [fun i => center D M i i hb le_rfl]
  rw [← map_sum, entries_trace D.tensor.traceless, map_zero]

theorem hasLineDerivAt (i j : Fin 3) (hl : l < x 0) (hr : x 0 < r) (v : Point 2) :
    HasLineDerivAt ℝ (value D M l r i j)
      (lineDeriv ℝ (value D M l r i j) x v) x v := by
  have hd := direction M D i j (lt_min (sub_pos.mpr hl) (sub_pos.mpr hr)) le_rfl v
  rwa [hd.lineDeriv]

/-- The tensor divergence vanishes in the normed space of operators
on the original GNS representation. All components use the same map. -/
theorem divergence (j : Fin 3) (hl : l < x 0) (hr : x 0 < r) :
    (∑ i : Fin 3, lineDeriv ℝ (value D M l r i j) x (Pi.single i 1)) = 0 := by
  have hb := lt_min (sub_pos.mpr hl) (sub_pos.mpr hr)
  have hc := conserved_of_multiplet (tangent h p ha) (Probe.conformal h p) D.tensor
  have he : (∑ i : Fin 3, descendant (tangent h p ha) (Probe.scale h p) 3
      (Pi.single i 1) (D.W (component i j))) = 0 := hc.div j
  simp_rw [fun i => (direction M D i j hb le_rfl (Pi.single i 1)).lineDeriv]
  rw [← map_sum, ← Finset.smul_sum, he, smul_zero, map_zero]

theorem fderiv_divergence (j : Fin 3) (hl : l < x 0) (hr : x 0 < r) :
    (∑ i : Fin 3, fderiv ℝ (value D M l r i j) x (Pi.single i 1)) = 0 := by
  refine Eq.trans (Finset.sum_congr rfl ?_) (divergence D M j hl hr)
  intro i _
  exact ((analytic M D i j hl hr).differentiableAt.hasFDerivAt.hasLineDerivAt
    (Pi.single i 1)).lineDeriv.symm

def matrix (ξ η : GNS.space R) : (GNS.space R →L[ℂ] GNS.space R) →L[ℂ] ℂ :=
  (innerSL ℂ ξ).comp (ContinuousLinearMap.apply ℂ (GNS.space R) η)

theorem matrix_apply (ξ η : GNS.space R) (T : GNS.space R →L[ℂ] GNS.space R) :
    matrix ξ η T = ⟪ξ, T η⟫_ℂ := rfl

theorem matrix_deriv (i j : Fin 3) (hl : l < x 0) (hr : x 0 < r) (v : Point 2)
    (ξ η : GNS.space R) :
    HasLineDerivAt ℝ (fun q => ⟪ξ, value D M l r i j q η⟫_ℂ)
      ⟪ξ, lineDeriv ℝ (value D M l r i j) x v η⟫_ℂ x v :=
  ((matrix ξ η).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (hasLineDerivAt D M i j hl hr v)

theorem matrix_divergence (j : Fin 3) (hl : l < x 0) (hr : x 0 < r) (ξ η : GNS.space R) :
    (∑ i : Fin 3, lineDeriv ℝ (fun q => ⟪ξ, value D M l r i j q η⟫_ℂ) x (Pi.single i 1)) = 0 := by
  simp_rw [fun i => (matrix_deriv D M i j hl hr (Pi.single i 1) ξ η).lineDeriv]
  simpa only [map_sum, map_zero, matrix_apply] using
    congrArg (matrix ξ η) (divergence D M j hl hr)

end StressTensor.IsingIII.RealTime.Divergence
end
