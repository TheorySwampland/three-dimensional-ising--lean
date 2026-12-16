module

public import UniqueCFT.Lattice.Report.Null.Resampling.Result

/-! Pointwise polynomial decay on any closed space of localized
readings is uniform after allowing a higher input seminorm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Radial TopologicalSpace Topology
open scoped Classical NNReal

local instance (priority := high) (Y : Type) : TopologicalSpace ↥(localized Y) :=
  localTopology Y

variable {Y : Type} [Fintype Y]

theorem base_uniform (w : Weight) (a : Y) (u : Space Y)
    (N : Submodule ℝ ↥(localized Y)) (hN : IsClosed (N : Set ↥(localized Y))) (d p : ℕ)
    (h : ∀ f ∈ N, ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
      (1+(j:ℝ))^d * gauge p (base w a u j f) ≤ C) :
    ∃ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ N, ∀ j : ℕ,
      (1+(j:ℝ))^d * gauge p (base w a u j f) ≤ C * gauge K f := by
  have : IsCompletelyMetrizableSpace ↥(localized Y) := local_complete Y
  have : IsCompletelyMetrizableSpace ↥N := hN.isCompletelyMetrizableSpace
  have : ContinuousSMul ℝ ↥(localized Y) := (local_withSeminorms Y).continuousSMul
  have : IsTopologicalAddGroup ↥(localized Y) := (local_withSeminorms Y).isTopologicalAddGroup
  let r : ℕ → ℝ≥0 := fun j => ⟨(1+(j:ℝ))^d,by positivity⟩
  let L : ℕ → ↥N →ₗ[ℝ] ↥(localized Y) := fun j => (base w a u j).comp N.subtype
  let P : ℕ → Seminorm ℝ ↥N := fun j => r j • (gauge p).comp (L j)
  have hb : BddAbove (Set.range P) := by
    rw [Seminorm.bddAbove_range_iff]
    intro f
    obtain ⟨C,_,hc⟩ := h f f.property
    exact ⟨C,Set.forall_mem_range.mpr hc⟩
  have hc (j) : Continuous (P j) :=
    (continuous_const (y := (r j:ℝ))).mul
      (((local_withSeminorms Y).continuous_seminorm p).comp
        ((base_continuous w a u j).comp continuous_subtypeVal))
  have ht : Continuous (⇑(⨆ j, P j)) := by
    rw [Seminorm.coe_iSup_eq hb]
    exact Seminorm.continuous_iSup P hc hb
  obtain ⟨s,C,_,hh⟩ := Seminorm.bound_comp_of_isInducing (σ₁₂ := RingHom.id ℝ) (E := ↥N) (F := ↥(localized Y)) (p := ⨆ j, P j) (f := N.subtype)
    ht (local_withSeminorms Y)
    (show IsInducing N.subtype from IsInducing.subtypeVal)
  have hs : s.sup (gauge (Y := Y)) ≤ gauge (s.sup id) :=
    Finset.sup_le fun k hk f => gauge_mono f (Finset.le_sup (f := id) hk)
  refine ⟨s.sup id,C,C.property,fun f hf j => ?_⟩
  exact ((le_ciSup hb j : P j ≤ ⨆ i, P i) ⟨f,hf⟩).trans
    ((hh ⟨f,hf⟩).trans (mul_le_mul_of_nonneg_left (hs f) C.property))

end UniqueCFT.Report.Null.Resampling
end
