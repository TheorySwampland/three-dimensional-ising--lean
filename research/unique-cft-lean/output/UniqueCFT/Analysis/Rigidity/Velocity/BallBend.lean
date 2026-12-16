module

public import UniqueCFT.Analysis.Rigidity.Velocity.BallAffine
public import UniqueCFT.Analysis.Rigidity.Velocity.Bend
import Mathlib.Tactic.Linarith

/-! Local analytic stress estimate. At a dual obstruction, the
weighted variation of the edge tensions must be arbitrarily large
relative to the energy, in units of the enclosing radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Ball

open Set Filter Metric Finset
open scoped Topology RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → ℝ} {ε : ℝ}

theorem bend_control (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∀ᶠ z in 𝓝 (0:E × ℝ), 0 < z.2 →
      ∀ (n : ℕ) (p : ℕ → E) (l b a : ℕ → ℝ), (∀ i ≤ n, p i ∈ closedBall z.1 z.2) →
      (∀ i, 0 ≤ l i) → l n = 0 → (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ a i) →
      tension p l a n ≤ C * defect F p l b a n +
        (ε*z.2) * ∑ i ∈ range (n+1), ‖bend p l i‖ := by
  obtain ⟨C,hC,h⟩ := affine hF hz hn hε
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with z hs hr n p l b a hp hℓ hl hb ha
  obtain ⟨u,_,k,hk,hfit⟩ := hs hr
  have hV (i : ℕ) : ∃ v, i ≤ n → v ∈ body F C (p i) ∧
      ‖(v-u)-k • (p i-z.1)‖ ≤ ε*z.2 := by
    by_cases hi : i ≤ n
    · obtain ⟨v,hv,_,he⟩ := (hfit _ (hp i hi)).1
      exact ⟨v,fun _ => ⟨hv,he⟩⟩
    exact ⟨0,fun ht => (hi ht).elim⟩
  choose V hv using hV
  exact bend_estimate hl hℓ hb ha u z.1 hk.1 V
    (fun i hi => (hv i hi).1) (fun i hi => (hv i hi).2)

theorem high_variation (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∀ᶠ z in 𝓝 (0:E × ℝ), 0 < z.2 →
      ¬Chain.Speed (closedBall z.1 z.2) F C →
      ∃ (n : ℕ) (p : ℕ → E) (l b a : ℕ → ℝ), (∀ i ≤ n, p i ∈ closedBall z.1 z.2) ∧
      (∀ i, 0 ≤ l i) ∧ (∀ i, n ≤ i → l i = 0) ∧ (∀ i, 0 ≤ b i) ∧ (∀ i, 0 ≤ a i) ∧
      C * defect F p l b a n < tension p l a n/2 ∧
      tension p l a n < (ε*z.2) * ∑ i ∈ range (n+1), ‖bend p l i‖ := by
  obtain ⟨C,hC,h⟩ := bend_control hF hz hn (half_pos hε)
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with z hs hr hf
  obtain ⟨n,p,l,b,a,hp,hℓ,hl,hb,ha,he⟩ := dual (zero_le_one.trans hC) hf
  change C * defect F p l b a n < tension p l a n/2 at he
  refine ⟨n,p,l,b,a,hp,hℓ,hl,hb,ha,he,?_⟩
  linarith only [hs hr n p l b a hp hℓ (hl n le_rfl) hb ha,he]

end UniqueCFT.Rigidity.Velocity.Ball
end
