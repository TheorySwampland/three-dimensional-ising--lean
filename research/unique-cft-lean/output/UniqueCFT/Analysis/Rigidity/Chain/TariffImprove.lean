module

public import UniqueCFT.Analysis.Rigidity.Chain.TariffStay
public import UniqueCFT.Analysis.Rigidity.Chain.TariffWorkSum
public import UniqueCFT.Analysis.Rigidity.Chain.TariffExpense
public import UniqueCFT.Analysis.Rigidity.Chain.TariffRise
import Mathlib.Tactic.Linarith

/-! The first variation of the work is paid by the edge fees and
the two endpoint caps, strictly at both ends. Taking a common
positive time gives another admissible path with larger profit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Tariff

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {v : E → ℝ} {ω : Form E} {β ε K : ℝ} {U : E → E}
    {n : ℕ} {p : ℕ → E}

theorem Decrease.improve (h : Decrease S β ε v ω U K)
    (hn : 0 < n) (hp : ∀ i ≤ n, p i ∈ S) (hs : ∀ i < n, short v 1 (p i) (p (i+1))) :
    ∃ q : ℕ → E, (∀ i ≤ n, q i ∈ S) ∧ profit β ε v ω p n < profit β ε v ω q n := by
  have hv := positive_path hn hs
  obtain ⟨a,ha,h₁⟩ := h.work_deriv hp hs
  obtain ⟨b,hb,h₂⟩ := h.expense_deriv hp hs
  obtain ⟨c,hc,h₃⟩ := h.endCost _ (hp 0 (Nat.zero_le _)) (hv 0 (Nat.zero_le _))
  obtain ⟨d,hd,h₄⟩ := h.endCost _ (hp n le_rfl) (hv n le_rfl)
  have hu := abs_rise ha ((hb.fun_add hc).fun_add hd) (endpoint_loss h₁ h₂ h₃ h₄)
  obtain ⟨t,ht,he⟩ := ((h.path_stays hn hp hs).and hu).exists
  refine ⟨fun i => p i-t • U (p i),ht,?_⟩
  simp only [zero_smul,sub_zero] at he
  unfold profit
  linarith only [he]

end UniqueCFT.Rigidity.Chain.Tariff
end
