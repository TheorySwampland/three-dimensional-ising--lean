module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitLogPacket
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSum
public import UniqueCFT.Analysis.Rigidity.Velocity.Dual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A uniform logarithmic budget for balanced packets yields the
simultaneous speed estimate, including arbitrarily long chains. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ}

theorem LogCurrent.speed (h : LogCurrent E) (hF : AnalyticAt ℝ F 0)
    (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), Chain.Speed (closedBall 0 r) F C := by
  obtain ⟨N,B,hB,hh⟩ := h
  let ε := 1/(2*(B+1))
  have hε : 0 < ε := by unfold ε; positivity
  have ht : ε * B ≤ 1/2 := by unfold ε; field_simp; linarith
  obtain ⟨C,hC,r,hr,hs⟩ := log_packet hF hz hn N hε
  refine ⟨C,hC,r,hr,?_⟩
  by_contra hd
  obtain ⟨n,p,l,b,a,hp,hℓ,hl,hb,ha,hbad⟩ := dual (zero_le_one.trans hC) hd
  obtain ⟨m,u,α,g,hu,hfull,hsize,hnet,hα,hm,he,hcost⟩ :=
    hh F p l b a n (hl n le_rfl) hℓ
  have hpacket := hs p l b a n hp hb ha
  have hv := sum_le_sum (s := univ) fun j _ =>
    hpacket (u j) (α j) (g j) (hu j) (hα j) (hsize j) (hnet j) (hm j) (he j)
  rw [sum_sub_distrib,← mul_sum,sum_add_distrib,← mul_sum,
    full_sum hfull (fun i => a i*‖p i‖^2),
    full_sum hfull (fun i => ‖p i‖*‖force F p l b a i‖),
    full_price (F := F) (p := p) (b := b) (a := a) (hl n le_rfl) hfull] at hv
  have h₀ : 0 ≤ ∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2 :=
    sum_nonneg fun i _ => mul_nonneg (hℓ i) (sq_nonneg _)
  have h₁ : 0 ≤ ∑ i ∈ range (n+1), a i * ‖p i‖^2 :=
    sum_nonneg fun i _ => mul_nonneg (ha i) (sq_nonneg _)
  exact hbad.not_ge (by linarith only [hv,h₁,mul_le_mul_of_nonneg_left hcost hε.le,
    mul_le_mul_of_nonneg_right ht h₀])

end UniqueCFT.Rigidity.Velocity.Circuit
end
