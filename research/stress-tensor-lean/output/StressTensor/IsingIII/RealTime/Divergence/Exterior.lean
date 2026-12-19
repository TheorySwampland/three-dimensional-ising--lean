module

public import StressTensor.IsingIII.RealTime.Translate
public import StressTensor.IsingIII.RadialSpin.Odd.Basic
import StressTensor.Shear.Fusion.Record
import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.Tactic.Linarith

/-! Replacement of the calibrated cubic shell by a spherical insertion.
The test for equality on the exterior consists of two arbitrary complex
L² readings. Their product is never required to be square integrable. -/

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
open UniqueCFT.Diamond.Domain.Magnetic.Plane (foot)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : Source h p ha) (M : Unit.Model μ R p) {l r b ρ : ℝ} {x v : Point 2}

theorem exterior (hle : b ≤ min (x 0 - l) (r - x 0)) :
    below l ∪ above r ⊆ Joint.exterior x b := by
  intro z hz
  change b < dist z x
  have he := dist_le_pi_dist z x 0
  rw [Real.dist_eq] at he
  rcases hz with hz | hz
  · change z 0 < l at hz
    linarith only [hz, (le_min_iff.mp hle).1, neg_le_abs (z 0 - x 0), he]
  · change r < z 0 at hz
    linarith only [hz, (le_min_iff.mp hle).2, le_abs_self (z 0 - x 0), he]

theorem outside (hle : b ≤ min (x 0 - l) (r - x 0)) :
    below l ∪ above r ⊆ outsideAt x b := by
  intro z hz
  have hg : b < dist z x := exterior hle hz
  rw [dist_eq_norm] at hg
  exact hg.trans_le (norm_le_euclidean_radius _)

theorem shifted_gap (hle : b ≤ min (x 0 - l) (r - x 0)) (hv : ρ + radius v ≤ b) :
    ρ ≤ min ((x+v) 0 - l) (r - (x+v) 0) := by
  have hg := (norm_le_pi_norm v 0).trans (norm_le_euclidean_radius v)
  rw [Real.norm_eq_abs] at hg
  rw [Pi.add_apply]
  exact le_min (by linarith only [(le_min_iff.mp hle).1, hv, (abs_le.mp hg).1])
    (by linarith only [(le_min_iff.mp hle).2, hv, (abs_le.mp hg).2])

theorem cube_pair (A : Tensor) {F : Ambient (Probe.law μ p)}
    (hF : F ∈ localSpace (Probe.law μ p) (Joint.exterior x ρ)) :
    ⟪D.data.stress x ρ A, F⟫_ℝ =
      ⟪insertAt (tangent h p ha) (Probe.scale h p) 3 (D.W A) x ρ, F⟫_ℝ := by
  rw [Source.data, RadialSpin.stress_inner h p ha D.W x ρ A hF, insertAt,
    real_inner_smul_left, Real.rpow_ofNat, ← Shear.Fusion.shell_dual, real_inner_comm (D.W A)]

/-- Center-dependent bare insertion with fixed endpoint times. Only
the open slab between the endpoints is used for differentiation. -/
def value (l r : ℝ) (i j : Fin 3) (x : Point 2) : GNS.space R →L[ℂ] GNS.space R :=
  if hl : l < x 0 then
    if hr : x 0 < r then
      D.bare M (foot x) (component i j) (sub_pos.mpr hl) (sub_pos.mpr hr)
    else 0
  else 0

theorem value_eq (i j : Fin 3) (hl : l < x 0) (hr : x 0 < r) :
    value D M l r i j x =
      D.bare M (foot x) (component i j) (sub_pos.mpr hl) (sub_pos.mpr hr) := by
  rw [value, dite_eq_left hl, dite_eq_left hr]

/-- An arbitrary bounded replacement with the same exterior readings
yields the same operator on the full magnetic reconstruction. -/
theorem value_of_exterior (i j : Fin 3) (hρ : 0 < ρ)
    (hle : ρ ≤ min (x 0 - l) (r - x 0)) {f : Ambient (Probe.law μ p)}
    (hf : Joint.Capped (μ := Probe.law μ p) f)
    (he : ∀ F ∈ localSpace (Probe.law μ p) (below l ∪ above r),
      ⟪insertAt (tangent h p ha) (Probe.scale h p) 3 (D.W (component i j)) x ρ, F⟫_ℝ =
        ⟪f, F⟫_ℝ) :
    value D M l r i j x = segment M (tangent h p ha) hf l r := by
  have hl := sub_pos.mp (hρ.trans_le (le_min_iff.mp hle).1)
  have hr := sub_pos.mp (hρ.trans_le (le_min_iff.mp hle).2)
  rw [value_eq D M i j hl hr, D.bare_at M x _ hl hr hρ hle]
  apply ContinuousLinearMap.ext
  intro η
  apply ext_inner_left ℂ
  intro ξ
  rw [segment_inner, segment_inner]
  refine multiplier_exchange _ _ (U := below l ∪ above r) ?_
    (record_mono Set.subset_union_left (receive_below M _ l ξ))
    (record_mono Set.subset_union_right (receive_above M _ r η))
  intro F hF
  exact (cube_pair D _ (localSpace_mono _ (exterior hle) hF)).trans (he F hF)

end StressTensor.IsingIII.RealTime.Divergence
end
