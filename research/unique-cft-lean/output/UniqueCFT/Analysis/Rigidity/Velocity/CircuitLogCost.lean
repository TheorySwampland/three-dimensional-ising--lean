module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitVariation
public import UniqueCFT.Analysis.Rigidity.Velocity.RateRay
public import UniqueCFT.Analysis.Rigidity.Velocity.AngularFamily
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSparse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The fee at an endpoint is the unsigned residual moment times
the distance to the reference log radius. Equal length gaps incur
no fee when they use their own common reference. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Real
open scoped Classical RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {p : ℕ → E} {J : Fin (n+1) → E} {w α : Fin (n+1) → ℝ}
    {ε C : ℝ} {u : ℝ → ℝ} {h : ℕ → ℝ}

def Consistent (p : ℕ → E) (w : Fin (n+1) → ℝ) (h : ℕ → ℝ) : Prop :=
  ∀ q ∈ gaps (sites Fin.val w), ‖chord p q‖ = 0 → h q.1 = h q.2

def logFee (p : ℕ → E) (ρ h : ℕ → ℝ) (q : ℕ × ℕ) : ℝ :=
  if ‖chord p q‖ = 0 then 0 else
    |ρ q.1| * |log ‖chord p q‖ - h q.1| + |ρ q.2| * |log ‖chord p q‖ - h q.2|

def logPrice (p : ℕ → E) (J : Fin (n+1) → E) (w α : Fin (n+1) → ℝ)
    (h : ℕ → ℝ) : ℝ :=
  ∑ q ∈ gaps (sites Fin.val w), logFee p (residual p Fin.val J w α) h q

theorem logPrice_nonneg : 0 ≤ logPrice p J w α h := by
  refine sum_nonneg fun q _ => ?_
  unfold logFee
  split
  · exact le_rfl
  exact add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

private theorem fee_bound (hu : Blend u C ε) (r x b : ℝ) :
    |((u x-1)-(u r-1))*b| ≤ ε*(|b| * |r-x|) := by
  rw [sub_sub_sub_cancel_right,abs_mul,mul_comm |b|,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rcases le_total x r with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr (hu.anti he)),abs_of_nonneg (sub_nonneg.mpr he)]
    exact hu.drop x r he
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hu.anti he)),
    abs_of_nonpos (sub_nonpos.mpr he),neg_sub]
  exact hu.drop r x he

theorem logarithmic_work (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ α i)
    (hJ : net J w = 0) (hm : (∑ i, w i * ⟪J i,p i⟫) = -(∑ i, w i * α i))
    (hu : Blend u C ε) (hh : Consistent p w h) :
    (∑ q ∈ gaps (sites Fin.val w), ⟪flow Fin.val J w q.1,chord p q⟫) ≤
      (∑ q ∈ gaps (sites Fin.val w), u (log ‖chord p q‖)*⟪flow Fin.val J w q.1,chord p q⟫) +
        ε * logPrice p J w α h := by
  let ρ := residual p Fin.val J w α
  let s := fun q : ℕ × ℕ => if ‖chord p q‖ = 0 then u (h q.1)-1 else u (log ‖chord p q‖)-1
  let f := fun i => u (h i) - 1
  have hs (q) (_ : q ∈ gaps (sites Fin.val w)) : 0 ≤ s q := by
    unfold s
    split <;> exact sub_nonneg.mpr (hu.bounds _).1
  have hv := weighted_work (p := p) (z := Fin.val) hw ha hJ hm s hs f
    (fun _ => sub_nonneg.mpr (hu.bounds _).1)
  have he : (∑ q ∈ gaps (sites Fin.val w), turnover ρ f s q) ≤ ε * logPrice p J w α h := by
    rw [logPrice,mul_sum]
    refine sum_le_sum fun q hq => ?_
    unfold turnover s f logFee
    split
    · simp only [hh q hq ‹_›,sub_self,zero_mul,abs_zero,add_zero,mul_zero,le_refl]
    rw [mul_add]
    exact add_le_add (fee_bound hu _ _ _) (fee_bound hu _ _ _)
  have ht : (∑ q ∈ gaps (sites Fin.val w), s q * ⟪flow Fin.val J w q.1,p q.2-p q.1⟫) =
      (∑ q ∈ gaps (sites Fin.val w), u (log ‖chord p q‖) * ⟪flow Fin.val J w q.1,chord p q⟫) -
      (∑ q ∈ gaps (sites Fin.val w), ⟪flow Fin.val J w q.1,chord p q⟫) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    change s q * ⟪flow Fin.val J w q.1,chord p q⟫ = _
    by_cases hn : ‖chord p q‖ = 0
    · rw [norm_eq_zero.mp hn,inner_zero_right,mul_zero,mul_zero,sub_zero]
    rw [show s q = _ from ite_eq_right hn,sub_mul,one_mul]
  rw [ht] at hv
  unfold ρ at he
  linarith only [he,hv]

end UniqueCFT.Rigidity.Velocity.Circuit
end
