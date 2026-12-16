module

public import UniqueCFT.Lattice.Report.Arc.Far.Susceptible
import Mathlib.Topology.Semicontinuity.Basic

/-! A pointwise bounded family of readings on the full rapid space
is bounded by one seminorm. There is no summability requirement
on the indexing set. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open Null Filter TopologicalSpace
open scoped TensorProduct Classical Topology

variable {Y B : Type} {I : Type*}

theorem bounded_read (F : I → ↥(localized Y) →ₗ[ℝ] ℝ)
    (hc : let _ := localTopology Y; ∀ i, Continuous (F i))
    (hb : ∀ f, ∃ C : ℝ, ∀ i, |F i f| ≤ C) :
    ∃ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ f i, |F i f| ≤ C * gauge p f := by
  rcases isEmpty_or_nonempty I with he|he
  · exact ⟨0,0,le_rfl,fun _ i => isEmptyElim i⟩
  let _ := localTopology Y
  have : IsCompletelyMetrizableSpace ↥(localized Y) := local_complete Y
  have : IsTopologicalAddGroup ↥(localized Y) := (local_withSeminorms Y).isTopologicalAddGroup
  have : ContinuousSMul ℝ ↥(localized Y) := (local_withSeminorms Y).continuousSMul
  have ht (f) : BddAbove (Set.range fun i => |F i f|) := by
    obtain ⟨C,hC⟩ := hb f
    exact ⟨C,by rintro _ ⟨i,rfl⟩; exact hC i⟩
  have hu (f i) : |F i f| ≤ ⨆ j, |F j f| := le_ciSup (ht f) i
  let q : Seminorm ℝ ↥(localized Y) := Seminorm.ofSMulLE (fun f => ⨆ i, |F i f|)
    (by simp)
    (fun f g => ciSup_le fun i => by
      rw [map_add]
      exact (abs_add_le _ _).trans (add_le_add (hu _ _) (hu _ _)))
    (fun c f => ciSup_le fun i => by
      rw [map_smul,smul_eq_mul,abs_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hu _ _) (abs_nonneg _))
  have hl : LowerSemicontinuous q :=
    lowerSemicontinuous_ciSup (f := fun i f => |F i f|) ht fun i =>
      (hc i).abs.lowerSemicontinuous
  obtain ⟨s,C,_,hv⟩ := Seminorm.bound_of_continuous (local_withSeminorms Y) q
    (q.continuous_of_lowerSemicontinuous hl)
  let p := s.sup id
  have hs : s.sup (gauge (Y := Y)) ≤ gauge p :=
    Finset.sup_le fun j hj f => gauge_mono f (Finset.le_sup (f := id) hj)
  exact ⟨p,C,C.coe_nonneg,fun f i => (hu f i).trans
    ((hv f).trans (mul_le_mul_of_nonneg_left (hs f) C.coe_nonneg))⟩

variable [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]

theorem uniform_read (F : I → Local B Y →ₗ[ℝ] ℝ)
    (hc : let _ := localTopology Y; ∀ i c, Continuous
      (fun f : ↥(localized Y) => F i (c ⊗ₜ[ℝ] f)))
    (hb : ∀ f, ∃ C : ℝ, ∀ i, |F i f| ≤ C) :
    ∃ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ f i, |F i f| ≤ C * total p f := by
  let e := Module.finBasis ℝ B
  let G j i := (F i).comp (TensorProduct.mk ℝ B ↥(localized Y) (e j))
  have hh (j) := bounded_read (G j) (fun i => hc i (e j)) fun f => hb (e j ⊗ₜ[ℝ] f)
  choose p C hC h using hh
  let P := Finset.univ.sup p
  refine ⟨P,∑ j, C j,Finset.sum_nonneg fun j _ => hC j,fun f i => ?_⟩
  conv_lhs => rw [← reassemble e f,map_sum]
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have hp : p j ≤ P := Finset.le_sup hj
  exact (h j (coefficient (e.coord j) f) i).trans
    (mul_le_mul_of_nonneg_left ((gauge_mono _ hp).trans (total_le _ f j)) (hC j))

end UniqueCFT.Report.Arc.Far
end
