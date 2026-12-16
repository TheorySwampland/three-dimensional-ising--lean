module

public import UniqueCFT.Lattice.Planar.Mixed.Net
public import UniqueCFT.Lattice.Planar.Curve
public import UniqueCFT.Entropy.Planar.AETransport

/-! Removing a point from an open quantum window and its classical
record. The two removals use the same local generation property. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open Geometry.Wedge MeasureTheory Coupling Narrow Set PulseWord.Algebra
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {U V E : Set ℂ} {φ : TemperedField ≃ᵐ TemperedField}

theorem AETransport.conjugate_diagonal_le (t : AETransport globalGerm μ.toMeasure φ)
    (hm : Adapted μ.toMeasure (localGerm U) (localGerm V) φ) :
    conjugate t.motion (diagonal μ V) ≤ diagonal μ U := by
  rw [conjugate_le,diagonal,algebra_le]
  intro T hT
  apply mem_conjugate.mpr
  exact reading_diagonal _ (t.reading hm hT)

theorem AETransport.conjugate_diagonal (t : AETransport globalGerm μ.toMeasure φ)
    (hm : Adapted μ.toMeasure (localGerm U) (localGerm V) φ)
    (hn : Adapted μ.toMeasure (localGerm V) (localGerm U) φ.symm) :
    diagonal μ U = conjugate t.motion (diagonal μ V) := by
  refine le_antisymm ?_ (t.conjugate_diagonal_le hm)
  have hh := t.symm.conjugate_diagonal_le hn
  rw [t.motion_symm,conjugate_le] at hh
  exact hh

theorem point_cover (z : ℂ) : CurveCover {z} :=
  (CurveCover.smooth (γ := fun _ => z) (u := 0) (v := 1) zero_le_one
    contDiffOn_const).mono (singleton_subset_iff.mpr ⟨0,left_mem_Icc.mpr zero_le_one,rfl⟩)

theorem frontier_puncture (hc : CurveCover (frontier U)) (z : ℂ) :
    CurveCover (frontier (U \ {z})) :=
  hc.frontier_diff ((point_cover z).mono (frontier_subset_closure.trans
    isClosed_singleton.closure_eq.subset))

variable (hμ : IsSubsequentialScalingLimit ν p a μ)

include hμ

theorem diagonal_le_of_curve (hc : CurveCover (frontier U)) (he : CurveCover E)
    (hi : interior U \ E ⊆ interior V) : diagonal μ U ≤ diagonal μ V := by
  let M : FieldRecord := ⟨⨆ _ : Unit, localGerm V,iSup_le fun _ => localGerm_le _⟩
  have hh : ∀ z ∈ interior U \ E, ∃ d : ℝ, 0 < d ∧ localGerm (Metric.ball z d) ≤ M.val := by
    intro z hz
    obtain ⟨d,hd,hsub⟩ := Metric.isOpen_iff.mp isOpen_interior z (hi hz)
    exact ⟨d,hd,(localGerm_mono (hsub.trans interior_subset)).trans
      (le_iSup (fun _ : Unit => localGerm V) ())⟩
  rw [diagonal,algebra_le]
  exact readings_mem_of_generation (R := fun _ : Unit => localGerm V)
    (localGerm_le_globalGerm _) (fun _ => localGerm_le_globalGerm _)
    ((locallyGenerated (ν := ν) hμ).events M hc he hh) (fun _ => reading_diagonal V)

theorem diagonal_puncture (hc : CurveCover (frontier U)) (z : ℂ) :
    diagonal μ (U \ {z}) = diagonal μ U := by
  refine le_antisymm (diagonal_mono μ sdiff_subset)
    (diagonal_le_of_curve hμ hc (point_cover z) ?_)
  exact interior_maximal (sdiff_subset_sdiff_left interior_subset)
    (isOpen_interior.sdiff isClosed_singleton)

theorem Records.net_puncture (D : Records μ) (ho : IsOpen U) (z : ℂ) :
    D.net (U \ {z}) = D.net U := by
  refine le_antisymm (D.isotone sdiff_subset) ?_
  apply D.net_le_of_curve (locallyGenerated (ν := ν) hμ) (point_cover z)
  intro x hx
  obtain ⟨d,hd,hsub⟩ := Metric.isOpen_iff.mp (ho.sdiff isClosed_singleton) x hx
  exact ⟨d,hd,D.isotone hsub⟩

end UniqueCFT.Entropy.Planar
end
