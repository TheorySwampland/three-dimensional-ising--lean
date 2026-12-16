module

public import UniqueCFT.Lattice.Isolated.Inner
public import UniqueCFT.Lattice.Isolated.Bound

/-! The exterior trial has finite mutual information for every compact
inclusion. Recovery only requires a collar on the inside of the exterior
boundary, with no continuity assumption on the commutant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Isolated

open Entropy Entropy.Sweep PulseWord.Algebra StripWindow Planar
open Coupling (globalGerm)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter MeasureTheory Metric Set

variable {ν : CriticalState} {p : NormalizationTest} {a N : ℕ → ℝ} {μ : FieldLaw}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    {X U A : Set ℂ}

theorem controlled_inner (ν : CriticalState) (hN : Tendsto N atTop atTop)
    (hx : Window X) (hu : IsOpen U) (hb : Bornology.IsBounded U) (hi : closure X ⊆ U) :
    ∃ C, ∀ ω, Controlled (innerPair X U N ω) C := by
  obtain ⟨C,h⟩ := controlled ν hN hx hu hi
  exact ⟨C,h (fun n => ball 0 (n:ℝ) \ U)
    (fun n => (window_ball 0 _).sdiff ⟨hu.measurableSet,hb⟩)
    (fun _ => disjoint_sdiff_self_right)⟩

include hμ

theorem finite (hx : IsOpen X) (hx' : Bornology.IsBounded X)
    (ha : IsOpen A) (hne : A.Nonempty) (hi : closure X ⊆ A) :
    FiniteInfo (vacuum globalGerm μ.toMeasure) (D.net X) (D.net A).commutant := by
  obtain ⟨δ,hδ,he⟩ := hx'.isCompact_closure.exists_thickening_subset_open ha hi
  rw [thickening_closure] at he
  let U := thickening (δ/2) X
  have hb : Bornology.IsBounded U := hx'.thickening
  have hxu : closure X ⊆ U := closure_subset_thickening (half_pos hδ) X
  have hua : closure U ⊆ A := (thickening_inside hδ (half_lt_self hδ) X).trans he
  let T (n : ℕ) := (a n)⁻¹
  have hT : Tendsto T atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hμ.1.2, Eventually.of_forall hμ.1.1⟩)
  obtain ⟨_,hc⟩ := controlled_inner ν hT ⟨hx.measurableSet,hx'⟩ isOpen_thickening hb hxu
  obtain ⟨ω,hω⟩ := ae_mem_cell.exists
  have hr := recover_exterior D hμ hT (.of_forall fun _ => (inv_inv _).symm)
    hω hx hx' (subset_closure.trans hxu)
  exact (hr.mono le_rfl (exterior_le D hμ hb ha hne hua)).integrable (norm_vacuum _ _) (hc ω)

theorem lower (hN : Tendsto N atTop atTop) (ha : ∀ᶠ n in atTop, a n = (N n)⁻¹)
    (hx : IsOpen X) (hb : Bornology.IsBounded X)
    (hu : IsOpen U) (hu' : Bornology.IsBounded U)
    (ho : IsOpen A) (hne : A.Nonempty) (hi : closure X ⊆ U) (hj : closure U ⊆ A)
    {z : ℝ} (hz : z < mutualInfo (vacuum globalGerm μ.toMeasure) (D.net X) (D.net A).commutant) :
    ∀ᵐ ω ∂law, ∀ᶠ n in atTop, z < (innerPair X U N ω n).cost ν := by
  obtain ⟨_,hc⟩ := controlled_inner ν hN ⟨hx.measurableSet,hb⟩ hu hu' hi
  filter_upwards [ae_mem_cell] with ω hω
  have hr := recover_exterior D hμ hN ha hω hx hb (subset_closure.trans hi)
  exact StripWindow.lower ν (norm_vacuum _ _) (hc ω)
    (hr.mono le_rfl (exterior_le D hμ hu' ho hne hj)) hz

end UniqueCFT.Isolated
end
