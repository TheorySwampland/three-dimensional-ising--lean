module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitOne
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSum
public import UniqueCFT.Analysis.Rigidity.Velocity.Dual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The signed packet terms recombine to minus the entire edge
energy. This absorbs the angular loss uniformly in the number of
vertices. The positive radial term only loses a fixed speed factor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Set Metric
open scoped RealInnerProductSpace

private theorem allowance {B K : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ K) :
    ∃ ε > (0:ℝ), (K+1)*ε*B ≤ 1/2 := by
  refine ⟨1/(2*(K+1)*(B+1)),by positivity,?_⟩
  field_simp
  linarith

private theorem absorb {B K C ε X Y Z T : ℝ} (hc : 1 ≤ C) (hk : 0 ≤ K)
    (hε : 0 ≤ ε) (he : (K+1)*ε*B ≤ 1/2) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (ht : T ≤ B*X) (h : Y/C ≤ -X + (K+1)*ε*T + C*Z) :
    (X+Y)/2 ≤ C^2*Z := by
  have hu : Y/C ≤ -X/2 + C*Z := by
    linarith only [h,mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (K+1)*ε),
      mul_le_mul_of_nonneg_right he hx]
  have hh := (div_le_iff₀ (one_pos.trans_le hc)).mp hu
  linarith only [hh,le_mul_of_one_le_left hx hc,hy]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ}

theorem Criterion.speed (h : Criterion E) (hF : AnalyticAt ℝ F 0)
    (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), Chain.Speed (closedBall 0 r) F C := by
  obtain ⟨N,B,hB,K,hK,h⟩ := h
  obtain ⟨ε,hε,he⟩ := allowance hB hK
  obtain ⟨C,hC,r,hr,hs⟩ := packet_price hF hz hn N hK hε
  refine ⟨C^2,one_le_pow₀ hC,r,hr,?_⟩
  by_contra hd
  obtain ⟨n,p,l,b,a,hp,hℓ,hl,hb,ha,hbad⟩ := dual (sq_nonneg C) hd
  obtain ⟨m,u,hu,hfull,hsize,hz',hcost,hA⟩ := h F p l b a n (hl n le_rfl) hℓ
  have hpacket := hs p l b a n hp hb ha
  have ht := sum_le_sum (s := univ) fun j _ =>
    hpacket (u j) (hu j) (hsize j) (hz' j) (hA j)
  rw [← sum_div,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    full_sum hfull (fun i => a i*‖p i‖^2),
    full_price (F := F) (p := p) (b := b) (a := a) (hl n le_rfl) hfull,
    full_sum hfull (fun i => ‖p i‖*‖force F p l b a i‖)] at ht
  exact hbad.not_ge (absorb hC hK hε.le he
    (sum_nonneg fun i _ => mul_nonneg (hℓ i) (sq_nonneg _))
    (sum_nonneg fun i _ => mul_nonneg (ha i) (sq_nonneg _)) hcost ht)

theorem PrefixCurrent.speed (h : PrefixCurrent E) (hF : AnalyticAt ℝ F 0)
    (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), Chain.Speed (closedBall 0 r) F C :=
  h.criterion.speed hF hz hn

end UniqueCFT.Rigidity.Velocity.Circuit
end
