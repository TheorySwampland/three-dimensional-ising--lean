module

public import UniqueCFT.Conformal.Kelvin.Law
public import UniqueCFT.Conformal.Kelvin.Window
public import UniqueCFT.Entropy.Planar.AETransport
public import UniqueCFT.Lattice.GermJoin.Split

/-! A single sample transformation transports the whole time-zero
record and all windows with rectifiable boundary. The puncture at
zero is removed by local generation for the actual Ising limit.
This includes the unbounded exteriors of the resampling cores. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Kelvin

open MeasureTheory Filter Set Metric Coupling Entropy.Planar QFTInfra.Foundation
open Narrow (CurveCover)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ : ℝ} {φ : TemperedField → TemperedField}

private theorem pole_cover : CurveCover {0} :=
  (CurveCover.smooth (γ := fun _ => 0) (u := 0) (v := 1) zero_le_one
    contDiffOn_const).mono (singleton_subset_iff.mpr ⟨0,left_mem_Icc.mpr zero_le_one,rfl⟩)

theorem Reads.germ (h : Reads μ Δ φ) (hg : LocallyGenerated μ)
    (hp : MeasurePreserving φ μ.toMeasure μ.toMeasure) (U : Set ℂ)
    (hc : CurveCover (frontier U)) :
    Adapted μ.toMeasure (localGerm (Geometry.Kelvin.inv ⁻¹' U)) (localGerm U) φ := by
  let N : FieldRecord := ⟨(inferInstance : MeasurableSpace TemperedField) ⊓
    pullEvents μ.toMeasure (localGerm (Geometry.Kelvin.inv ⁻¹' U)) φ,mem_Iic.mpr inf_le_left⟩
  have hn : Adapted μ.toMeasure (localGerm (Geometry.Kelvin.inv ⁻¹' U)) N.val φ := adapted_iff.mpr inf_le_right
  have hl : ∀ z ∈ interior U \ {0}, ∃ d : ℝ, 0 < d ∧ localGerm (ball z d) ≤ N.val := by
    intro z hz
    have ho := Filter.inter_mem (mem_interior_iff_mem_nhds.mp hz.1)
      (isClosed_singleton.isOpen_compl.mem_nhds hz.2)
    obtain ⟨d,hd,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ho
    have hv : closedBall z d ⊆ U := hs.trans inter_subset_left
    have h₀ : 0 ∉ closedBall z d := fun h => (hs h).2 rfl
    have ha := (h.compact (isCompact_closedBall z d) h₀).mono
      (localGerm_mono (preimage_mono (f := Geometry.Kelvin.inv) hv))
      (localGerm_mono ball_subset_closedBall)
    exact ⟨d,hd,le_inf (localGerm_le _) (adapted_iff.mp ha)⟩
  intro s hs
  obtain ⟨t,ht,he⟩ := hg.events N hc pole_cover hl s hs
  obtain ⟨v,hv,he'⟩ := hn _ ht
  refine ⟨v,hv,?_⟩
  filter_upwards [hp.quasiMeasurePreserving.ae he,he'] with x hx hy
  exact hx.trans hy

theorem germs (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ) :
    ∃ φ : TemperedField ≃ᵐ TemperedField, φ.symm = φ ∧
      AETransport globalGerm μ.toMeasure φ ∧
      ∀ U : Set ℂ, CurveCover (frontier U) →
        Adapted μ.toMeasure (localGerm (Geometry.Kelvin.inv ⁻¹' U)) (localGerm U) φ := by
  obtain ⟨φ,hφ,hp,he⟩ := sample hμ hcf
  have ht := Reads.germ (show Reads μ Δ φ from he) (locallyGenerated (ν := ν) hμ) hp
  have hu := ht univ (by rw [frontier_univ]; exact CurveCover.empty)
  rw [preimage_univ] at hu
  exact ⟨φ,hφ,⟨hp,hu,by rwa [hφ]⟩,ht⟩

end UniqueCFT.Kelvin
end
