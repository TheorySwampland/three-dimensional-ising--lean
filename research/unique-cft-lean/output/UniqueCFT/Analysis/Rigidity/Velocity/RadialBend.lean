module

public import UniqueCFT.Analysis.Rigidity.Velocity.Radial
public import UniqueCFT.Analysis.Rigidity.Velocity.Bend
public import UniqueCFT.Analysis.Rigidity.Velocity.MildUnit
import Mathlib.Tactic.Linarith

/-! At a normalized obstruction the variation of edge forces diverges
even with the weight given separately by each vertex radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Filter Finset
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → ℝ} {p : ℕ → E} {l b a : ℕ → ℝ} {n : ℕ} {C ε : ℝ}

theorem Near.force_le (i : ℕ) {u : E} (hu : Near F ε (p i) u)
    (hb : 0 ≤ b i) (ha : 0 ≤ a i) (l : ℕ → ℝ) :
    ⟪bend p l i,p i⟫ + (1-ε)*(a i*‖p i‖^2) ≤
    (1+ε)*(‖p i‖*‖force F p l b a i‖) + ε*(‖p i‖*‖bend p l i‖) := by
  have ht := (real_inner_le_norm (force F p l b a i) u).trans
    (mul_le_mul_of_nonneg_left hu.size (norm_nonneg _))
  change ⟪bend p l i + b i • gradient F (p i) + a i • p i,u⟫ ≤ _ at ht
  rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    inner_gradient_left] at ht
  have hs := (abs_real_inner_le_norm (bend p l i) _).trans
    (mul_le_mul_of_nonneg_left hu.1 (norm_nonneg _))
  rw [inner_sub_right] at hs
  linarith only [ht,mul_nonneg hb hu.2,mul_le_mul_of_nonneg_left hu.rate ha,(abs_le.mp hs).1]

theorem radial_bend (hl : l n = 0) (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ a i)
    {U : E → E} (hu : ∀ i ≤ n, Near F ε (p i) (U (p i))) :
    (∑ i ∈ range n, l i*‖p (i+1)-p i‖^2) +
      (1-ε)*(∑ i ∈ range (n+1), a i*‖p i‖^2) ≤
      (1+ε)*defect F p l b a n + ε*(∑ i ∈ range (n+1), ‖p i‖*‖bend p l i‖) := by
  have he := bend_sum p p hl
  simp only [real_inner_self_eq_norm_sq] at he
  rw [← he,defect,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i hi =>
    (hu i (Nat.le_of_lt_succ (mem_range.mp hi))).force_le i (hb i) (ha i) l

theorem mild_variation (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) (he : ε ≤ 1/4) (hC : 2 ≤ C) :
    ∃ S ∈ 𝓝 (0:E), ∀ T ⊆ S, ¬Chain.MildSpeed T F C →
      ∃ (n : ℕ) (p : ℕ → E) (l b a : ℕ → ℝ), (∀ i ≤ n, p i ∈ T) ∧
        (∀ i, 0 ≤ l i) ∧ (∀ i, n ≤ i → l i = 0) ∧
        (∀ i, 0 ≤ b i) ∧ (∀ i, 0 ≤ a i) ∧
        (∑ i ∈ range (n+1), a i*‖p i‖^2) = 1 ∧
        C * defect F p l b a n + (∑ i ∈ range n, l i*‖p (i+1)-p i‖^2)/4 < 1/2 ∧
        1/4 + (∑ i ∈ range n, l i*‖p (i+1)-p i‖^2) <
          ε*(∑ i ∈ range (n+1), ‖p i‖*‖bend p l i‖) := by
  obtain ⟨U,h⟩ := near_radial hF hz hn hε
  refine ⟨{x | Near F ε x (U x)},h,?_⟩
  intro T ht hfail
  obtain ⟨n,p,l,b,a,hp,hℓ,hl,hb,ha,hu,hd⟩ := mild_unit (by linarith : 0 ≤ C) hfail
  refine ⟨n,p,l,b,a,hp,hℓ,hl,hb,ha,hu,hd,?_⟩
  have hv := radial_bend (hl n le_rfl) hb ha (U := U) (p := p) (ε := ε)
    (F := F) (fun i hi => ht (hp i hi))
  rw [hu] at hv
  have hx : 0 ≤ ∑ i ∈ range n, l i*‖p (i+1)-p i‖^2 :=
    sum_nonneg fun i _ => mul_nonneg (hℓ i) (sq_nonneg _)
  have hf : 0 ≤ defect F p l b a n := defect_nonneg
  linarith only [hv,hd,he,hx,mul_le_mul_of_nonneg_right (by linarith : 1+ε ≤ C) hf]

end UniqueCFT.Rigidity.Velocity
end
