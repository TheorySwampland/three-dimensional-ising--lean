module

public import UniqueCFT.Conformal.Radial.BlockSplit
public import UniqueCFT.Analysis.Scaling.BlockTail

/-! A packet formula starting after one regularizing step suffices.
Each observed coefficient is divided by its positive base, and
discarding the first term does not change convergence at infinity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.LocalFunctional

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ ρ : ℝ} {b : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (h : LocalFunctional μ F ρ)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem expansion_of_block_succ (hρ : 0 < ρ) (hp : h.Periodic hμ) (hb : 1 < b)
    (A : E →L[ℝ] E) (q : E →L[ℝ] F)
    (hG : ∀ x, ∃ v : ℕ → Ambient μ,
      (∀ m, v m ∈ localSpace μ (inside (packetRadius m))) ∧
        Summable (fun m => (packetRadius m)^8 * ‖v m‖) ∧
          Tendsto (fun n : ℕ => q ((A^(n+1)) x) - h.block hμ hcf.1 (b^n) v) atTop (𝓝 0)) :
    ∃ Λ : Finset ℝ, (∀ z ∈ Λ, 1 ≤ z) ∧ ∀ x, ∃ c : ℝ → F,
      Tendsto (fun n : ℕ => q ((A^n) x) - ∑ z ∈ Λ, (z^n) • c z) atTop (𝓝 0) := by
  obtain ⟨Λ,hl,he⟩ := h.expansion_of_block hμ hcf hρ hp hb (fun x n => q ((A^(n+1)) x)) hG
  refine ⟨Λ,hl,fun x => ?_⟩
  obtain ⟨c,hc⟩ := he x
  refine ⟨fun z => z⁻¹ • c z,(tendsto_add_atTop_iff_nat 1).mp (hc.congr fun n => ?_)⟩
  dsimp only
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun z hz => ?_)
  rw [pow_succ,smul_smul,mul_assoc,mul_inv_cancel₀ (zero_lt_one.trans_le (hl z hz)).ne',mul_one]

theorem split_of_block_succ (hρ : 0 < ρ) (hp : h.Periodic hμ) (hb : 1 < b)
    [CompleteSpace E] {A : E →L[ℝ] E} {q : E →L[ℝ] F}
    (hA : IsCompactOperator A)
    (hq : ∀ x : E, q x = 0 → Tendsto (fun n : ℕ => (A^n) x) atTop (𝓝 0))
    (hG : ∀ x, ∃ v : ℕ → Ambient μ,
      (∀ m, v m ∈ localSpace μ (inside (packetRadius m))) ∧
        Summable (fun m => (packetRadius m)^8 * ‖v m‖) ∧
          Tendsto (fun n : ℕ => q ((A^(n+1)) x) - h.block hμ hcf.1 (b^n) v) atTop (𝓝 0)) :
    Nonempty (Scaling.Split A) := by
  obtain ⟨_,hl,he⟩ := h.expansion_of_block_succ hμ hcf hρ hp hb A q hG
  exact Scaling.split_of_expansion hA hq hl he

end UniqueCFT.Radial.LocalFunctional
end
