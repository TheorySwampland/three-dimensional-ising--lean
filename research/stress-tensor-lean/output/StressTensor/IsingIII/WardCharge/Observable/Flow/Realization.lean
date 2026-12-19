module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Observable.Flow.Definition
public import StressTensor.IsingIII.WardCharge.Observable.Flow.Preserve
import StressTensor.IsingIII.WardCharge.Observable.Flow.Extension.Main
import StressTensor.IsingIII.WardCharge.Observable.Flow.Motion.Main
import StressTensor.IsingIII.WardCharge.Observable.Flow.Support.Main
import StressTensor.IsingIII.WardCharge.Observable.Annulus.Main
import StressTensor.IsingIII.WardCharge.Surface.Geometry
import Mathlib.Tactic.Linarith

/-! Realization of the short conformal flow. A common cutoff supplies a
spatial motion and a bounded stress representative for each generator.
The local probability identity gives uniform estimates for the two
limits from magnetic products to integrable readings. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Flow

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology
open ConformalCharge (Generator strainWindow)
open StressTensor.IsingIII.WardCharge.Conformal (field field_compact)
open UniqueCFT.Coupling (localField localField_le)
open UniqueCFT.Radial (inside outside)
open QFTInfra.WightmanAxiom (WightmanFamily)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ η : FieldLaw}
    {R : WightmanFamily 2} {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion}
variable {r δ t : ℝ} {g : Generator} {χ : RealTest} {Z : TemperedField → ℝ}
open ConformalCharge.Observable.Flow (IsInverseFlow Reads ConformalWard)

private theorem inverse_motion (hc : HasCompactSupport ⇑χ)
    (h₁ : ∀ x, radius x ≤ 9*r/4 → χ x = 1) (h₀ : ∀ x, 3*r ≤ radius x → χ x = 0)
    (B : Deformation.Variation.Motion (field g χ hc)) (hδ : δ ≤ B.r)
    (ha : ∀ t, |t| < δ → ∀ x, radius x ≤ 2*r → radius (B.φ t x) < 9*r/4)
    (hb : ∀ t, |t| < δ → ∀ x, radius x ≤ r → radius ((B.φ t).symm x) < 2*r) :
    IsInverseFlow g χ r δ B.φ := by
  have he (x : Point 2) : Strain.velocity (field g χ hc) x =
      χ x • ConformalCharge.velocity g x :=
    funext fun i => mul_comm _ _
  have hd (t : ℝ) (ht : |t| < δ) (x : Point 2) := motion_deriv B t (ht.trans_le hδ) x
  simp_rw [he] at hd
  refine ⟨B.smooth, B.inverse, B.zero, fun t s h => motion_add B t s (h.trans_le hδ),
    ?_, hb, hd, ?_⟩
  · intro t x hx
    apply B.fixed
    rw [he, h₀ x hx, zero_smul]
  intro t ht x hx
  simpa only [h₁ _ (ha t ht x hx).le,one_smul] using hd t ht x

theorem reads_sample {v : Fin 3 → RealTest} (B : Deformation.Variation.Motion v)
    (hv : IsCompactFamily v) (Δ : ℝ) : Reads Δ B.φ (sample B hv Δ) := by
  refine ⟨sample_zero B hv Δ,fun t f hf => ?_⟩
  exact ⟨B.act Δ t f hf, (hf.comp_homeomorph (B.φ t)).mul_left, fun _ => rfl,
    sample_apply B hv Δ t f hf⟩

theorem conformal_ward (h : IsMagneticCFTLimit ν z μ R Δ)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hr : 0 < r) : ConformalWard μ Δ T r := by
  obtain ⟨χ,hc,h₁,h₀⟩ := exists_cutoff hr
  have hi : ∀ u, radius u ≤ 2*r → χ u = 1 := fun u hu => h₁ u (by linarith)
  have ho : ∀ u, 3*r ≤ radius u → χ u = 0 := fun u hu => h₀ u (by linarith)
  refine ⟨χ,hc,hi,ho,fun g => ?_⟩
  have hsup : ∀ x ∈ tsupport (strainWindow g χ),
      9*r/4 ≤ radius x ∧ radius x ≤ 11*r/4 := by
    intro x hx
    have ht := Surface.radius_continuous.tendsto x
    constructor
    · exact le_of_not_gt fun h => Conformal.outside_window g (χ := χ) (c := 1)
        ((ht.eventually_lt_const h).mono fun y hy => h₁ y hy.le) hx
    · exact le_of_not_gt fun h => Conformal.outside_window g (χ := χ) (c := 0)
        ((ht.eventually_const_lt h).mono fun y hy => h₀ y hy.le) hx
  obtain ⟨Z,hz⟩ := annular_representative h hℓ hT hr (Conformal.window_test g hc) hsup
  obtain ⟨B,hadd,_⟩ := exists_motion (field_compact g hc)
  obtain ⟨δ,hd,hδ,hs⟩ := motion_support B hadd hr
  have hflow := inverse_motion hc h₁ ho B hδ (fun t ht => (hs t ht).1)
    (fun t ht => (hs t ht).2.1)
  have hu (t : ℝ) (ht : |t| < δ) : Transported B Δ r t := (hs t ht).2.2 Δ
  have hl := local_law h hℓ hC hT hr hc hi ho hz B hδ hu
  let P := sample B (field_compact g hc) Δ
  refine ⟨Z,δ,B.φ,P,hd,hflow,reads_sample _ _ _,hl,hz,?_⟩
  obtain ⟨_,_,hb⟩ := hz.2.1
  have hm : Measurable Z := hz.1.mono (localField_le _) le_rfl
  apply weak_of_polynomial h hr (fun t => P t) (fun t ht => (hl t ht).1)
    (fun t ht => (hl t ht).2) Z hm hb
  intro n m f a hf ha hu' hv t ht
  exact response h hT hr hc ho hz B (ht.trans_le hδ) (hu t ht) hf ha hu' hv

end StressTensor.IsingIII.WardCharge.Observable.Flow
end
