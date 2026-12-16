module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitVariation
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitCriterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Estimate changes of rate through a local reference attached
to each occupied site. A gap of zero chord length may carry exactly
the rate of either endpoint whenever the references agree there. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Set
open scoped Classical RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    {p : ℕ → E} {z : ι → ℕ} {J : ι → E} {w α : ι → ℝ}
    {A r : ℕ × ℕ → ℝ} {h : ℕ → ℝ} {ε : ℝ}

theorem reference_work (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ α i)
    (hJ : net J w = 0) (hm : (∑ i, w i * ⟪J i,p (z i)⟫) = -(∑ i, w i * α i))
    (hr : ∀ q ∈ gaps (sites z w), 1 ≤ r q)
    (hh : ∀ i, 1 ≤ h i)
    (hz : ∀ q ∈ gaps (sites z w), ‖chord p q‖ = 0 → h q.1 = h q.2)
    (hε : 0 ≤ ε) (hA : ∀ q ∈ gaps (sites z w), 0 ≤ A q)
    (hu : ∀ q ∈ gaps (sites z w), 0 < ‖chord p q‖ → ∀ i, i = q.1 ∨ i = q.2 →
      |h i-r q| *|residual p z J w α i| ≤ ε*A q) :
    (∑ q ∈ gaps (sites z w), ⟪flow z J w q.1,chord p q⟫) ≤
      (∑ q ∈ gaps (sites z w), r q*⟪flow z J w q.1,chord p q⟫) +
        2*ε*(∑ q ∈ gaps (sites z w), A q) := by
  let ρ := residual p z J w α
  let s := fun q : ℕ × ℕ => if ‖chord p q‖ = 0 then h q.1-1 else r q-1
  let f := fun i => h i - 1
  have hs (q) (hq : q ∈ gaps (sites z w)) : 0 ≤ s q := by
    unfold s
    split
    · exact sub_nonneg.mpr (hh _)
    exact sub_nonneg.mpr (hr _ hq)
  have hv := weighted_work hw ha hJ hm s hs f (fun i => sub_nonneg.mpr (hh i))
  have he : (∑ q ∈ gaps (sites z w), turnover ρ f s q) ≤
      2*ε*(∑ q ∈ gaps (sites z w), A q) := by
    rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    rcases (norm_nonneg (chord p q)).eq_or_lt with h₀|hp
    · have h₁ : s q = h q.1-1 := ite_eq_left h₀.symm
      have h₂ := hz q hq h₀.symm
      rw [turnover,h₁,show f q.1 = h q.1-1 from rfl,show f q.2 = h q.2-1 from rfl,h₂,
        sub_self,zero_mul,zero_mul,abs_zero,zero_add]
      exact mul_nonneg (mul_nonneg (by norm_num) hε) (hA q hq)
    have hi (i) (hᵢ : i = q.1 ∨ i = q.2) :
        |(f i-s q)*ρ i| ≤ ε*A q := by
      rw [show s q = r q-1 from ite_eq_right hp.ne',
        show f i-(r q-1) = h i-r q by unfold f; ring,abs_mul]
      exact hu q hq hp i hᵢ
    rw [turnover,mul_assoc,two_mul]
    exact add_le_add (hi _ (Or.inl rfl)) (hi _ (Or.inr rfl))
  have ht : (∑ q ∈ gaps (sites z w), s q * ⟪flow z J w q.1,p q.2-p q.1⟫) =
      (∑ q ∈ gaps (sites z w), r q * ⟪flow z J w q.1,chord p q⟫) -
      (∑ q ∈ gaps (sites z w), ⟪flow z J w q.1,chord p q⟫) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun q _ => ?_
    change s q * ⟪flow z J w q.1,chord p q⟫ = _
    by_cases hn : ‖chord p q‖ = 0
    · rw [norm_eq_zero.mp hn,inner_zero_right,mul_zero,mul_zero,sub_zero]
    rw [show s q = r q-1 from ite_eq_right hn,sub_mul,one_mul]
  rw [ht] at hv
  unfold ρ at he
  linarith only [hv,he]

theorem comparable_mult {t d u v A ρ : ℝ}
    (hc : comparable ε 1 t d u v) (hp : 0 < t) (hd : t ≤ d) (he : 0 ≤ ε)
    (ha : 0 ≤ A) (hr : |ρ| ≤ t*A) :
    |u-v| *|ρ| ≤ ε*(d*A) := by
  have h := hc hp hd
  have hu : |u-v| *t ≤ ε*d := by
    rw [← abs_of_pos hp,← abs_mul,abs_le]
    refine ⟨?_,h.2.1⟩
    linarith only [mul_le_mul_of_nonneg_right h.1 hp.le,
      mul_le_mul_of_nonneg_left hd he]
  refine (mul_le_mul_of_nonneg_left hr (abs_nonneg _)).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hu ha

end UniqueCFT.Rigidity.Velocity.Circuit
end
