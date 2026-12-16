module

public import UniqueCFT.Conformal.Kelvin.Test
public import UniqueCFT.Entropy.Planar.PullEvent
public import UniqueCFT.Entropy.Transfer.GermClosure
public import UniqueCFT.Geometry.Kelvin
import Mathlib.Tactic.FinCases

/-! On a compact planar window away from the inversion center,
sufficiently small neighborhoods transform inside any prescribed
neighborhood of the image. This controls the decreasing raw records
without a simultaneous sample identity for all Schwartz tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Kelvin

open MeasureTheory Filter Set Metric Coupling Entropy.Planar QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {μ : FieldLaw} {Δ : ℝ} {φ : TemperedField → TemperedField}
    {U V : Set (Point 2)} {K : Set ℂ}

theorem inv_lift (z : ℂ) : inv (planeLift z) = planeLift (Geometry.Kelvin.inv z) := by
  have h : radius (planeLift z)^2 = Complex.normSq z := by
    simp [radius_sq_eq_dotProduct,dotProduct,Fin.sum_univ_succ,planeLift,Complex.normSq_apply]
  rw [inv,h]
  funext i
  fin_cases i <;>
    simp [planeLift,Geometry.Kelvin.inv,Complex.inv_re,Complex.inv_im,div_eq_mul_inv,mul_comm]

theorem lift_nonzero {z : ℂ} (hz : z ≠ 0) : planeLift z ≠ 0 := by
  intro h
  exact hz (Complex.ext (congrFun h 1) (congrFun h 2))

theorem neighborhood (hK : IsCompact K) (h0 : 0 ∉ K) (j : ℕ) :
    ∃ d : ℝ, 0 < d ∧ 0 ∉ thickening d (planeLift '' K) ∧
      MapsTo inv (thickening d (planeLift '' K))
        (germNeighborhood (Geometry.Kelvin.inv ⁻¹' K) j) := by
  let W := germNeighborhood (Geometry.Kelvin.inv ⁻¹' K) j
  let T : Set (Point 2) := {p | p ≠ 0 ∧ inv p ∈ W}
  have ho : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    exact Filter.inter_mem (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hp.1)
      ((inv_smooth hp.1).continuousAt.preimage_mem_nhds (isOpen_thickening.mem_nhds hp.2))
  have hs : planeLift '' K ⊆ T := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨lift_nonzero (fun e => h0 (e ▸ hz)),?_⟩
    rw [inv_lift]
    exact self_subset_thickening (germWidth_pos j) _
      (mem_image_of_mem _ (show Geometry.Kelvin.inv z ∈ Geometry.Kelvin.inv ⁻¹' K by simpa using hz))
  obtain ⟨d,hd,ht⟩ := (hK.image continuous_planeLift).exists_thickening_subset_open ho hs
  exact ⟨d,hd,fun h => (ht h).1 rfl,fun _ h => (ht h).2⟩

def Reads (μ : FieldLaw) (Δ : ℝ) (φ : TemperedField → TemperedField) : Prop :=
  ∀ f : RealTest, ∀ hf : Good f, ∀ᵐ ω ∂μ.toMeasure, φ ω f = ω (test Δ f hf)

theorem Reads.bulk (h : Reads μ Δ φ) (h0 : 0 ∉ U) (hv : MapsTo inv U V) :
    Adapted μ.toMeasure (localField V) (localField U) φ := by
  rw [adapted_iff]
  refine iSup_le fun f => iSup_le fun hf => iSup_le fun hu => ?_
  have hg : Good f := ⟨hf,fun hz => h0 (hu hz)⟩
  have ha : tsupport ⇑(test Δ f hg) ⊆ V :=
    (test_support Δ f hg).trans (image_subset_iff.mpr (fun _ hx => hv (hu hx)))
  rintro _ ⟨s,hs,rfl⟩
  refine ⟨_,measurable_eval (test_good Δ f hg).1 ha hs,?_⟩
  filter_upwards [h f hg] with ω hω
  change φ ω f ∈ s ↔ ω (test Δ f hg) ∈ s
  rw [hω]

theorem Reads.compact (h : Reads μ Δ φ) (hK : IsCompact K) (h0 : 0 ∉ K) :
    Adapted μ.toMeasure (localGerm (Geometry.Kelvin.inv ⁻¹' K)) (localGerm K) φ := by
  have hb := Geometry.Kelvin.bounded_preimage (U := K) (by rwa [hK.isClosed.closure_eq])
  rw [localGerm_eq hb,localGerm_eq hK.isBounded]
  refine Adapted.iInf (v := fun j => localField
    (germNeighborhood (Geometry.Kelvin.inv ⁻¹' K) j))
    (fun _ _ hj => localField_mono (germNeighborhood_antitone _ hj)) (fun j => ?_)
  obtain ⟨d,hd,h₀,hv⟩ := neighborhood hK h0 j
  exact (h.bulk h₀ hv).mono le_rfl (planeGerm_le_localField K hd)

end UniqueCFT.Kelvin
end
