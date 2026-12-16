module

public import UniqueCFT.Conformal.Radial.BlockShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An exponential layer bound absorbs all polynomial weights in
the radial comparison. The first step may regularize each input
before the finite packet formula applies. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter
open scoped Topology

variable {μ : FieldLaw} {γ C : ℝ}

theorem summable_packet_weight {v : ℕ → Ambient μ} (hγ : 0 ≤ γ) (hγ' : γ < 1)
    (hv : ∀ m, ‖v m‖ ≤ C*γ^m) :
    Summable (fun m => (packetRadius m)^8 * ‖v m‖) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one 8
    (show ‖γ‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg hγ])
  refine Summable.of_norm_bounded_eventually_nat (hs.mul_left ((20:ℝ)^8*C)) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have h₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h₂ : packetRadius m ≤ 20*m := by unfold packetRadius; linarith only [h₁]
  rw [Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul (pow_le_pow_left₀ (packetRadius_pos m).le h₂ 8) (hv m)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

namespace LocalFunctional

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {Δ ρ : ℝ} {b : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (h : LocalFunctional μ F ρ)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem split_of_weighted (hρ : 0 < ρ) (hp : h.Periodic hμ) (hb : 1 < b)
    {A : E →L[ℝ] E} {q : E →L[ℝ] F}
    (hA : IsCompactOperator A)
    (hq : ∀ x : E, q x = 0 → Tendsto (fun n : ℕ => (A^n) x) atTop (𝓝 0))
    (hV : ∀ x, ∃ v : ℕ → Ambient μ, ∃ C B γ : ℝ, 0 ≤ B ∧ 0 ≤ γ ∧ γ < 1 ∧
      (∀ m, v m ∈ localSpace μ (inside (packetRadius m))) ∧
      (∀ m, ‖v m‖ ≤ C*γ^m) ∧ ∀ᶠ n : ℕ in atTop,
        ‖q ((A^(n+1)) x) - h.block hμ hcf.1 (b^n) v‖ ≤ C * B^n * γ^(Nat.sqrt (b^n))) :
    Nonempty (Scaling.Split A) := by
  refine h.split_of_block_succ hμ hcf hρ hp hb hA hq fun x => ?_
  obtain ⟨v,C,B,γ,hB,hγ,hγ',hv,hw,ht⟩ := hV x
  refine ⟨v,hv,summable_packet_weight hγ hγ' hw,tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) ht
    (Scaling.tendsto_block_tail hb hB hγ hγ' C)

end LocalFunctional
end UniqueCFT.Radial
end
