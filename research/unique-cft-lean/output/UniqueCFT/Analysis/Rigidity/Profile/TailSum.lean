module

public import UniqueCFT.Analysis.Rigidity.Profile.GridSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Exterior summation in lattice units. A dyadic split gives a
uniform bound over arbitrary finite subsets, including the exact
excess power above dimension three. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Filter

variable {V : Type*} [NormedAddCommGroup V] {c K S : ℝ}
    {F : Grid (Fin 3) → V} {T : Finset (Grid (Fin 3))}

theorem grid_card (hS : 1 ≤ S) (ht : ∀ z ∈ T, ‖realPoint z‖ ≤ S) :
    (T.card:ℝ) ≤ (9*S)^3 := by
  have hh : T ⊆ Quadrature.active 1 S := by
    intro z hz
    by_contra ha
    let g := fun x : Vector => if ‖x‖ ≤ S then (1:ℝ) else 0
    have hs : ∀ x, g x ≠ 0 → ‖x‖ ≤ S := by
      intro x hx
      exact le_of_not_gt fun h => hx (ite_eq_right h.not_ge)
    have he := grid_active (b := 2) le_rfl hs 0 (z := z) (by rwa [pow_zero])
    have h₁ : site 2 0 z = realPoint z := by funext i; simp [site,realPoint]
    rw [h₁,show g (realPoint z) = 1 from ite_eq_left (ht z hz)] at he
    exact one_ne_zero he
  apply (Nat.cast_le.mpr (Finset.card_le_card hh)).trans
  simpa only [Nat.cast_one,mul_one] using Quadrature.active_card zero_lt_one hS

private theorem shell_sum (hc : 0 < c) (hS : 1 ≤ S) (hK : 0 ≤ K)
    (ht : ∀ z ∈ T, S < ‖realPoint z‖ ∧ ‖realPoint z‖ ≤ 2*S)
    (hf : ∀ z ∈ T, ‖F z‖ ≤ K / ‖realPoint z‖^(3+c)) :
    ∑ z ∈ T, ‖F z‖ ≤ 18^3 * K / S^c := by
  have hp := zero_lt_one.trans_le hS
  have ha : 1 ≤ 2*S := by linarith
  have hm := grid_card ha (fun z hz => (ht z hz).2)
  refine (Finset.sum_le_sum (g := fun _ => K / S^(3+c))
    (fun z hz => (hf z hz).trans (div_le_div_of_nonneg_left hK (by positivity)
      (Real.rpow_le_rpow hp.le (ht z hz).1.le (by positivity))))).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ K / S^(3+c))).trans_eq ?_
  rw [Real.rpow_add hp,show S^(3:ℝ) = S^3 by norm_cast]
  field_simp
  ring

private theorem dyadic_sum (hc : 0 < c) (hK : 0 ≤ K)
    {D : ℝ} (hD : 0 ≤ D) (hd : 18^3 + D / (2:ℝ)^c = D) (n : ℕ)
    (hS : 1 ≤ S) (ht : ∀ z ∈ T, S < ‖realPoint z‖ ∧ ‖realPoint z‖ ≤ 2^n*S)
    (hf : ∀ z ∈ T, ‖F z‖ ≤ K / ‖realPoint z‖^(3+c)) :
    ∑ z ∈ T, ‖F z‖ ≤ D * K / S^c := by
  have hp := zero_lt_one.trans_le hS
  induction n generalizing S T with
  | zero =>
    have hz : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z h => by
      have hv := ht z h
      rw [pow_zero,one_mul] at hv
      exact hv.1.not_ge hv.2
    rw [hz,Finset.sum_empty]
    positivity
  | succ n ih =>
    let p := fun z : Grid (Fin 3) => ‖realPoint z‖ ≤ 2*S
    have h₁ (z) (hz : z ∈ T.filter p) : S < ‖realPoint z‖ ∧ ‖realPoint z‖ ≤ 2*S :=
      ⟨(ht z (Finset.mem_filter.mp hz).1).1,(Finset.mem_filter.mp hz).2⟩
    have h₂ (z) (hz : z ∈ T.filter fun z => ¬p z) :
        2*S < ‖realPoint z‖ ∧ ‖realPoint z‖ ≤ 2^n*(2*S) := by
      obtain ⟨hz',hz''⟩ := Finset.mem_filter.mp hz
      rw [←mul_assoc,←pow_succ]
      exact ⟨lt_of_not_ge hz'',(ht z hz').2⟩
    rw [←Finset.sum_filter_add_sum_filter_not T p]
    refine (add_le_add
      (shell_sum hc hS hK h₁ (fun z hz => hf z (Finset.mem_filter.mp hz).1))
      (ih (by linarith : 1 ≤ 2*S) h₂ (fun z hz => hf z (Finset.mem_filter.mp hz).1)
        (by positivity))).trans_eq ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le]
    calc
      _ = (18^3 + D / (2:ℝ)^c) * K / S^c := by field_simp
      _ = D * K / S^c := by rw [hd]

theorem tail_sum (V : Type*) [NormedAddCommGroup V] [CompleteSpace V] (hc : 0 < c) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (K S : ℝ) (F : Grid (Fin 3) → V), 0 ≤ K → 1 ≤ S →
      (∀ z, ‖realPoint z‖ ≤ S → F z = 0) →
      (∀ z, S < ‖realPoint z‖ → ‖F z‖ ≤ K / ‖realPoint z‖^(3+c)) →
      Summable F ∧ ∑' z, ‖F z‖ ≤ D*K/S^c := by
  let D := 18^3 * (2:ℝ)^c / ((2:ℝ)^c - 1)
  have h₂ : 1 < (2:ℝ)^c := Real.one_lt_rpow (by norm_num) hc
  have hp := sub_pos.mpr h₂
  have hD : 0 ≤ D := by unfold D; positivity
  have hd : 18^3 + D / (2:ℝ)^c = D := by unfold D; field_simp; ring
  refine ⟨D,hD,fun K S F hK hS hz ht => ?_⟩
  have hu (U : Finset (Grid (Fin 3))) : ∑ z ∈ U, ‖F z‖ ≤ D*K/S^c := by
    have he : ∀ᶠ n : ℕ in atTop, ∀ z ∈ U, ‖realPoint z‖ ≤ (2:ℝ)^n * S := by
      refine (eventually_all_finset U).mpr fun z _ => ?_
      have hh := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
      filter_upwards [hh.eventually (eventually_ge_atTop ‖realPoint z‖)] with n hn
      exact hn.trans (le_mul_of_one_le_right (by positivity) hS)
    obtain ⟨n,hn⟩ := he.exists
    let T := U.filter (fun z => S < ‖realPoint z‖)
    have hT : ∑ z ∈ T, ‖F z‖ = ∑ z ∈ U, ‖F z‖ := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun z hzu hzt => ?_
      have hs : ‖realPoint z‖ ≤ S := le_of_not_gt fun h => hzt (Finset.mem_filter.mpr ⟨hzu,h⟩)
      rw [hz z hs,norm_zero]
    rw [←hT]
    exact dyadic_sum hc hK hD hd n hS
      (fun z hu => ⟨(Finset.mem_filter.mp hu).2,hn z (Finset.mem_filter.mp hu).1⟩)
      (fun z hu => ht z (Finset.mem_filter.mp hu).2)
  have hf := summable_of_sum_le (f := fun z => ‖F z‖) (fun _ => norm_nonneg _) hu
  exact ⟨hf.of_norm,hf.tsum_le_of_sum_le hu⟩

end UniqueCFT.Rigidity.Profile
end
