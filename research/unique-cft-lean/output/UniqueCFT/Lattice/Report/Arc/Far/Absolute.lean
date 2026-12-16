module

public import UniqueCFT.Lattice.Report.Null.Baire
public import UniqueCFT.Lattice.Report.Null.Dense
import Mathlib.Analysis.SpecificLimits.Normed

/-! A pointwise absolutely summable family of continuous linear
readings on the rapid space is bounded, in total variation, by a
single gauge. This follows from the Baire property of the space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open Null Filter TopologicalSpace
open scoped Topology

theorem absolute_bound {Y I : Type} (F : I → ↥(localized Y) →ₗ[ℝ] ℝ)
    (hc : let _ := localTopology Y; ∀ i, Continuous (F i))
    (hs : ∀ f, Summable (fun i => F i f)) :
    ∃ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ f, (∑' i, |F i f|) ≤ C * gauge p f := by
  let _ := localTopology Y
  have : IsCompletelyMetrizableSpace ↥(localized Y) := local_complete Y
  have : IsTopologicalAddGroup ↥(localized Y) := (local_withSeminorms Y).isTopologicalAddGroup
  have : ContinuousSMul ℝ ↥(localized Y) := (local_withSeminorms Y).continuousSMul
  let q : Seminorm ℝ ↥(localized Y) := Seminorm.ofSMulLE (fun f => ∑' i, |F i f|)
    (by simp)
    (fun f g => by
      rw [←(hs f).abs.tsum_add (hs g).abs]
      exact (hs _).abs.tsum_le_tsum (fun i => by rw [map_add]; exact abs_add_le _ _)
        ((hs f).abs.add (hs g).abs))
    (fun c f => by
      simp only [map_smul,smul_eq_mul,abs_mul,Real.norm_eq_abs,tsum_mul_left]
      exact le_rfl)
  have ht : LowerSemicontinuous q := by
    intro f a ha
    have hu : a < ∑' i, |F i f| := ha
    obtain ⟨s,hs'⟩ := ((hs f).abs.hasSum.eventually (lt_mem_nhds hu)).exists
    have h : Continuous (fun g => ∑ i ∈ s, |F i g|) := continuous_finsetSum _ fun i _ => (hc i).abs
    filter_upwards [h.continuousAt.eventually (lt_mem_nhds hs')] with g hg
    exact lt_of_lt_of_le hg ((hs g).abs.sum_le_tsum s fun _ _ => abs_nonneg _)
  have hh := q.continuous_of_lowerSemicontinuous ht
  obtain ⟨s,C,_,hu⟩ := Seminorm.bound_of_continuous (local_withSeminorms Y) q hh
  let p := s.sup id
  have he : s.sup (gauge (Y := Y)) ≤ gauge p :=
    Finset.sup_le fun j hj f => gauge_mono f (Finset.le_sup (f := id) hj)
  exact ⟨p,C,C.coe_nonneg,fun f => (hu f).trans (mul_le_mul_of_nonneg_left (he f) C.coe_nonneg)⟩

end UniqueCFT.Report.Arc.Far
end
