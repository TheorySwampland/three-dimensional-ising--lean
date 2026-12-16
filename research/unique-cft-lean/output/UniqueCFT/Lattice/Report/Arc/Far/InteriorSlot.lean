module

public import UniqueCFT.Lattice.Report.Arc.Far.InteriorGrowth
public import UniqueCFT.Lattice.Report.Arc.Far.UniformRead
import Mathlib.Tactic.Ring

/-! The linear map from one input marker into a retained level is
controlled by a polynomial in the interior radius. The matrix powers
on the two slots are deliberately left outside this map. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open Null TensorProduct
open Rigidity.Profile (base_one)
open scoped TensorProduct Classical

variable {A B U H Y : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup H] [Module ℝ H]
    {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (D : Differential A B) (M : Mark A U →ₗ[A] Local A Y) (V : Local B Y)
    (L : Local B Y →ₗ[B] Mark B H) (E : X →ₗ[ℝ] Mark A U) (G : Mark B H →ₗ[ℝ] Z)
    {b : ℕ} (hb : 2 ≤ b)

def interiorSlot (r : ℕ) : X →L[ℝ] Z :=
  (G ∘ₗ L.restrictScalars ℝ ∘ₗ interiorLinear D M V (taper hb r 0) ∘ₗ E).toContinuousLinearMap

theorem interiorSlot_apply (r : ℕ) (x : X) :
    interiorSlot D M V L E G hb r x = G (L (interior D M (E x) V (taper hb r 0))) := by
  rw [← interiorLinear_apply]
  rfl

variable [FiniteDimensional ℝ B] [FiniteDimensional ℝ Z]

theorem level_norm (hL : let _ := localTopology Y; ScalarRead L) :
    ∃ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ F, ‖G (L F)‖ ≤ C * total p F := by
  let e := Module.finBasis ℝ Z
  let R (j) : Local B Y →ₗ[ℝ] ℝ :=
    (e.coord j) ∘ₗ G ∘ₗ L.restrictScalars ℝ
  have ht (j) : ∃ p : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ F, |R j F| ≤ K * total p F := by
    obtain ⟨p,K,hK,h⟩ := uniform_read (fun _ : Unit => R j)
      (fun _ c => hL c ((e.coord j) ∘ₗ G)) (fun f => ⟨|R j f|,fun _ => le_rfl⟩)
    exact ⟨p,K,hK,fun f => h f ()⟩
  choose p K hK h using ht
  refine ⟨Finset.univ.sup p,∑ j, K j * ‖e j‖,Finset.sum_nonneg
    (fun j _ => mul_nonneg (hK j) (norm_nonneg _)),fun F => ?_⟩
  conv_lhs => rw [← e.sum_repr (G (L F))]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [norm_smul,Real.norm_eq_abs,mul_right_comm (K j)]
  exact mul_le_mul_of_nonneg_right ((h j F).trans (mul_le_mul_of_nonneg_left
    (total_mono (Finset.le_sup hj) _) (hK j))) (norm_nonneg _)

theorem interiorSlot_bound (hL : let _ := localTopology Y; ScalarRead L) :
    ∃ s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ r, ‖interiorSlot D M V L E G hb r‖ ≤ C * ((b:ℝ)^r)^s := by
  obtain ⟨p,K,hK,h⟩ := level_norm L G hL
  let e := Module.finBasis ℝ X
  let c j := (e.coord j).toContinuousLinearMap
  choose W hW hw using fun j => fixed_interior D M (E (e j)) V hb p
  refine ⟨3+p,∑ j, ‖c j‖ * K * W j, Finset.sum_nonneg
    (fun j _ => mul_nonneg (mul_nonneg (norm_nonneg _) hK) (hW j)),fun r => ?_⟩
  let P := interiorSlot D M V L E G hb r
  have he : P = ∑ j, (c j).smulRight (P (e j)) := by
    ext x
    have ht := congrArg P (e.sum_repr x).symm
    rw [map_sum] at ht
    rw [sum_apply]
    exact ht.trans (Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl)
  change ‖P‖ ≤ _
  rw [he,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (ContinuousLinearMap.norm_smulRight_apply _ _).le.trans ?_
  rw [show P (e j) = _ from interiorSlot_apply D M V L E G hb r (e j)]
  refine (mul_le_mul_of_nonneg_left ((h _).trans
    (mul_le_mul_of_nonneg_left (hw j r) hK)) (norm_nonneg _)).trans_eq ?_
  ring

end UniqueCFT.Report.Arc.Far
end
