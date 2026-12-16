module

public import UniqueCFT.Lattice.Report.Arc.Far.InteriorBound
public import UniqueCFT.Analysis.Rigidity.Profile.Short.Slots
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-! The two inverse powers on a colliding pair cost a fixed
power of the mesh, independent of the requested spatial seminorm.
Only the actual translation costs that seminorm order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D Null Arc Arc.Far
open Rigidity.Profile (base_one)
open _root_.UniqueCFT.Rigidity.Profile.Short (back)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical TensorProduct

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {B S : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B] {b : ℕ}

private theorem back_entry (hb : 2 ≤ b) (X : V ≃L[ℝ] V) :
    ∃ Q : ℕ, ∀ v : V, ∀ l : V →ₗ[ℝ] ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |l (back X n v)| ≤ C * ((b:ℝ)^n)^Q := by
  obtain ⟨Q,hQ⟩ := pow_unbounded_of_one_lt ‖X.symm.toContinuousLinearMap‖ (base_one hb)
  refine ⟨Q,fun v l => ?_⟩
  let L := l.toContinuousLinearMap
  refine ⟨‖L‖ * ‖v‖,by positivity,fun n => ?_⟩
  rw [←Real.norm_eq_abs]
  refine (L.le_opNorm _).trans ?_
  rw [mul_assoc,mul_comm ‖v‖]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  unfold back
  rw [←pow_mul,Nat.mul_comm n Q,pow_mul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,pow_succ',mul_assoc]
    exact (X.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul hQ.le ih (norm_nonneg _) (by positivity))

set_option maxHeartbeats 650000 in
theorem near_product (hb : 2 ≤ b) (X : V ≃L[ℝ] V) (Y : W ≃L[ℝ] W)
    (J : V →ₗ[ℝ] Local B S) (U : W →ₗ[ℝ] Local B S) :
    ∃ Q : ℕ, ∀ p : ℕ, ∀ v : V, ∀ w : W, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ z : Site,
      total p (prod B S (J (back X n v)) (shiftA B S z (U (back Y n w)))) ≤
        C * ((b:ℝ)^n)^Q * (1+(latticeRadius z:ℝ))^p := by
  let e := Module.finBasis ℝ V
  let f := Module.finBasis ℝ W
  obtain ⟨Q,hx⟩ := back_entry hb X
  obtain ⟨R,hy⟩ := back_entry hb Y
  refine ⟨Q+R,fun p v w => ?_⟩
  choose C hC hc using fun i => hx v (e.coord i)
  choose D hD hd using fun j => hy w (f.coord j)
  choose K hK hk using fun i j => total_shift_product p (J (e i)) (U (f j))
  refine ⟨∑ i, ∑ j, C i * D j * K i j,Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hC i) (hD j)) (hK i j),?_⟩
  intro n z
  let a i := e.coord i (back X n v)
  let c j := f.coord j (back Y n w)
  let F i j := prod B S (J (e i)) (shiftA B S z (U (f j)))
  have he : prod B S (J (back X n v)) (shiftA B S z (U (back Y n w))) =
      ∑ i, ∑ j, a i • c j • F i j := by
    conv_lhs => rw [← e.sum_repr (back X n v),← f.sum_repr (back Y n w)]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
      LinearMap.map_smul_of_tower]
    rw [Finset.sum_comm]
    rfl
  rw [he,Finset.sum_mul,Finset.sum_mul]
  refine (total_sum_le _ _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul,Finset.sum_mul]
  refine (total_sum_le _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [total_smul,total_smul]
  have hc' : 0 ≤ C i := hC i
  have hd' : 0 ≤ D j := hD j
  refine (mul_le_mul (hc i n) (mul_le_mul (hd j n) (hk i j z)
    (total_nonneg _ _) (by positivity)) (mul_nonneg (abs_nonneg _) (total_nonneg _ _))
      (by positivity)).trans_eq ?_
  rw [pow_add]
  ring

end UniqueCFT.Report.Profile
end
