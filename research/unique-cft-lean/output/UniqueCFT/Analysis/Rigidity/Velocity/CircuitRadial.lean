module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitCompress
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitOne
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The full sparse decomposition pays for the radial part even
without a sign condition on any of its occupied gaps. Thus a second,
partial decomposition needs to test only the edge energy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Set Metric Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ}

theorem radial_cost (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) :
    ∃ D ≥ (1:ℝ), ∃ r > (0:ℝ), ∀ (p : ℕ → E) (l b a : ℕ → ℝ) (n : ℕ),
      (∀ i ≤ n, p i ∈ closedBall 0 r) → (∀ i, 0 ≤ l i) → l n = 0 →
      (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ a i) →
      (∑ i ∈ range (n+1), a i*‖p i‖^2) ≤
        D * ((∑ i ∈ range n, l i*‖p (i+1)-p i‖^2) + defect F p l b a n) := by
  obtain ⟨N,B,hB,hs⟩ := (compress E).current
  obtain ⟨C,hC,r,hr,h⟩ := sample_full hF hz hn N zero_lt_one
  have hc := zero_lt_one.trans_le hC
  have h₁ : 0 ≤ (C+1)*B := by positivity
  refine ⟨C+(C+1)*B,hC.trans (le_add_of_nonneg_right h₁),r,hr,?_⟩
  intro p l b a n hp hℓ hl hb ha
  let J := fun i : Fin (n+1) => current F p l b a i
  let d := fun i => ‖p (i+1)-p i‖
  obtain ⟨m,u,hu,h₀,hsize,hJ,hcost⟩ := hs F p l b a n hl hℓ
  have bound (j : Fin m) :
      (∑ i, u j i*(a i*‖p i‖^2)) - C*(∑ i, u j i*(‖p i‖*‖force F p l b a i‖)) ≤
        (C+1)*cost d n Fin.val J (u j) := by
    have hm (i : ℕ) (hi : i ∈ sites Fin.val (u j)) : p i ∈ closedBall 0 r := by
      obtain ⟨t,_,rfl⟩ := mem_image.mp hi
      exact hp t (Nat.le_of_lt_succ t.isLt)
    obtain ⟨V,hV,hk,_⟩ := h p _ ((card_sites_le _ _).trans (hsize j)) hm
    apply (packet_vertex (l := l) (hu j) hb ha hC hV).trans
    have he (q) (hq : q ∈ gaps (sites Fin.val (u j))) :
        ‖chord V q - (0:ℝ) • chord p q‖ ≤ (C+1)*‖chord p q‖ := by
      rw [zero_smul,sub_zero]
      obtain ⟨ht,hb'⟩ := hk q hq
      have hh := norm_sub_norm_le (chord V q)
        (rate (chord p q) (chord V q) • chord p q)
      rw [norm_smul_of_nonneg (zero_le_one.trans ht.1)] at hh
      linarith only [hb',hh,mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (chord p q))]
    have ht := (gap_error (hJ j) p V (fun _ => 0) (by positivity) he).1
    rw [gap_sum (hJ j) V]
    simp only [zero_mul,sum_const_zero,chord] at ht
    exact neg_le_iff_add_nonneg'.mpr ht
  have hg := (sum_le_sum (s := univ) fun j _ => bound j)
  rw [sum_sub_distrib,←mul_sum,←mul_sum,full_sum h₀ (fun i => a i*‖p i‖^2),
    full_sum h₀ (fun i => ‖p i‖*‖force F p l b a i‖)] at hg
  have hx : 0 ≤ ∑ i ∈ range n, l i*‖p (i+1)-p i‖^2 :=
    sum_nonneg fun i _ => mul_nonneg (hℓ i) (sq_nonneg _)
  have hh := hg.trans (mul_le_mul_of_nonneg_left hcost (by positivity))
  have hd : 0 ≤ defect F p l b a n := defect_nonneg
  unfold defect at hd ⊢
  linarith only [hh,mul_nonneg hc.le hx,mul_nonneg h₁ hd]

end UniqueCFT.Rigidity.Velocity.Circuit
end
