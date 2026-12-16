module

public import UniqueCFT.Analysis.Rigidity.Velocity.AnchorPath
public import UniqueCFT.Analysis.Rigidity.Velocity.BendCompare
public import UniqueCFT.Analysis.Rigidity.Velocity.MildUnit
import Mathlib.Tactic.Linarith

/-! At a normalized obstruction, the bending forces have large
first moment even when every vertex is charged to its closest member
of an arbitrary fixed number of centers. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Metric Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type} [Fintype ι] [Nonempty ι]
    {S : Set E} {F : E → ℝ} {C ε : ℝ} {k : ℕ} {q V : ι → E} {u : ℝ → ℝ}
    {p : ℕ → E} {l b a : ℕ → ℝ} {n : ℕ}

theorem Anchors.bend (h : Anchors S F C ε k q V u) (hε : 0 ≤ ε)
    (hp : ∀ i ≤ n, p i ∈ S) (hl : l n = 0) (hℓ : ∀ i, 0 ≤ l i)
    (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ a i) (j : ℕ → ι) :
    (1-73*ε)*(∑ i ∈ range n, l i*‖p (i+1)-p i‖^2) +
      (∑ i ∈ range (n+1), a i*‖p i‖^2) ≤
      C*defect F p l b a n + 16*ε*∑ i ∈ range (n+1), ‖p i-q (j i)‖*‖bend p l i‖ := by
  obtain ⟨v,hv,hp'⟩ := h.path hε
  obtain ⟨U,hU,he⟩ := hp' n p hp
  simpa only [mul_sum,← mul_assoc] using
    bend_compare (r := fun i => 16*ε*‖p i-q (j i)‖) hl hℓ hb ha
      (fun i => v (p i)) U (fun i hi => hv _ (hp i hi)) (fun i hi => hU i hi (j i)) he

theorem anchor_variation (ι : Type) [Fintype ι] [Nonempty ι]
    (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) (he : ε ≤ 1/146) :
    ∃ C ≥ (1:ℝ), ∃ r > (0:ℝ), ∀ S ⊆ closedBall (0:E) r, ¬Chain.MildSpeed S F C →
      ∃ (n : ℕ) (p : ℕ → E) (l b a : ℕ → ℝ), (∀ i ≤ n, p i ∈ S) ∧
        (∀ i, 0 ≤ l i) ∧ (∀ i, n ≤ i → l i = 0) ∧
        (∀ i, 0 ≤ b i) ∧ (∀ i, 0 ≤ a i) ∧
        (∑ i ∈ range (n+1), a i*‖p i‖^2) = 1 ∧
        C * defect F p l b a n + (∑ i ∈ range n, l i*‖p (i+1)-p i‖^2)/4 < 1/2 ∧
        ∀ q : ι → E, (∀ j, q j ∈ closedBall 0 r) → ∀ j : ℕ → ι,
          1/2 + 3/4*(∑ i ∈ range n, l i*‖p (i+1)-p i‖^2) <
            16*ε*∑ i ∈ range (n+1), ‖p i-q (j i)‖*‖bend p l i‖ := by
  obtain ⟨C,hC,r,hr,h⟩ := anchor_ball (ι := ι) hF hz hn hε 0
  refine ⟨C,hC,r,hr,fun S hS hbad => ?_⟩
  obtain ⟨n,p,l,b,a,hp,hℓ,hl,hb,ha,hu,hd⟩ := mild_unit (zero_le_one.trans hC) hbad
  refine ⟨n,p,l,b,a,hp,hℓ,hl,hb,ha,hu,hd,fun q hq j => ?_⟩
  obtain ⟨V,u,_,hc⟩ := h _ hq
  have hv := hc.bend hε.le (fun i hi => hS (hp i hi)) (hl n le_rfl) hℓ hb ha j
  rw [hu] at hv
  have hx : 0 ≤ ∑ i ∈ range n, l i*‖p (i+1)-p i‖^2 :=
    sum_nonneg fun i _ => mul_nonneg (hℓ i) (sq_nonneg _)
  linarith only [hv,hd,mul_le_mul_of_nonneg_right he hx]

end UniqueCFT.Rigidity.Velocity
end
