module

public import UniqueCFT.Analysis.Rigidity.Velocity.ShellWindow
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A failed shell test localizes to points of small relative
diameter. The window cost is linear in inverse opening. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Shell

open Set Real
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {η ε B R t : ℝ} {S : Set E} {x y : E}

private theorem window_bound (e : E) (he : ‖e‖ = 1) (hB : 0 < B)
    (hR : 0 < R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    min 1 |B*⟪e,y⟫/R-B*⟪e,x⟫/R| * (‖x‖+‖y‖) ≤ (2*B)*‖y-x‖ := by
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _)
    (add_nonneg (norm_nonneg x) (norm_nonneg y))).trans ?_
  rw [← sub_div,← mul_sub,← inner_sub_right,abs_div,abs_mul,abs_of_pos hB,abs_of_pos hR]
  have hi := abs_real_inner_le_norm e (y-x)
  rw [he,one_mul] at hi
  refine (mul_le_mul_of_nonneg_left (add_le_add hx hy) (by positivity)).trans ?_
  rw [mul_add,div_mul_cancel₀ _ hR.ne']
  linarith only [mul_le_mul_of_nonneg_left hi hB.le]

private theorem narrow_norm [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (hB : 0 < B) (hR : 0 < R)
    (hw : ∀ i, |B*⟪b i,y⟫/R-B*⟪b i,x⟫/R| ≤ 2) :
    B*‖y-x‖ ≤ (Fintype.card ι:ℝ)*(2*R) := by
  have ht := norm_sum_le (Finset.univ : Finset ι) (fun i => ⟪b i,y-x⟫ • b i)
  rw [b.sum_repr'] at ht
  refine (mul_le_mul_of_nonneg_left ht hB.le).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (g := fun _ => 2*R) ?_).trans_eq ?_
  · intro i _
    have hi := hw i
    rw [← sub_div,← mul_sub,← inner_sub_right,abs_div,abs_mul,abs_of_pos hB,
      abs_of_pos hR] at hi
    rw [norm_smul,b.orthonormal.1,mul_one,Real.norm_eq_abs]
    exact (div_le_iff₀ hR).mp hi
  simp [nsmul_eq_mul]

omit [InnerProductSpace ℝ E] in
theorem zone_bounds (hx : x ∈ zone t) (hz : x ≠ 0) :
    ‖x‖ ≤ exp (t+1) ∧ exp (t+1) ≤ exp 2 * ‖x‖ := by
  change |log ‖x‖-t| ≤ 1 at hx
  rw [abs_le] at hx
  have h₁ := Real.exp_le_exp.mpr (by linarith : log ‖x‖ ≤ t+1)
  have h₂ := Real.exp_le_exp.mpr (by linarith : t+1 ≤ 2 + log ‖x‖)
  rw [exp_log (norm_pos_iff.mpr hz)] at h₁
  rw [exp_add 2,exp_log (norm_pos_iff.mpr hz)] at h₂
  exact ⟨h₁,h₂⟩

variable [FiniteDimensional ℝ E]

theorem local_cap (he : 0 ≤ ε) (hη : 0 ≤ η) (hB : 0 < B) (he' : ε ≤ 1)
    (hp : ∀ T ⊆ S ∩ zone t, (∀ x ∈ T, x ≠ 0) →
      (∀ x ∈ T, ∀ y ∈ T,
        B*‖y-x‖ ≤ (Module.finrank ℝ E:ℝ)*(2*(exp 2 * ‖x‖))) → Local F ε η T) :
    Local F ε (η + ε*(2*B)*(Module.finrank ℝ E:ℝ)) (S ∩ zone t) := by
  classical
  let b := stdOrthonormalBasis ℝ E
  let w := fun i x => B*⟪b i,x⟫/exp (t+1)
  refine Local.add_zero ?_ he' (by positivity)
  have hw : ∀ i ∈ Finset.univ, ∀ x ∈ (S ∩ zone t) \ {0}, ∀ y ∈ (S ∩ zone t) \ {0},
      min 1 |w i y-w i x| * (‖x‖+‖y‖) ≤ (2*B)*‖y-x‖ := by
    intro i _ x hx y hy
    exact window_bound _ (b.orthonormal.1 i) hB (exp_pos _)
      (zone_bounds hx.1.2 hx.2).1 (zone_bounds hy.1.2 hy.2).1
  have hk : ∀ T ⊆ (S ∩ zone t) \ {0}, Narrow w Finset.univ T → Local F ε η T := by
    intro T ht hn
    refine hp T (fun x hx => (ht hx).1) (fun x hx => (ht hx).2) ?_
    intro x hx y hy
    have hd := narrow_norm b hB (exp_pos (t+1)) (x := x) (y := y)
      (fun i => hn i (Finset.mem_univ i) y hy x hx)
    rw [Fintype.card_fin] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (zone_bounds (ht hx).1.2 (ht hx).2).2 (by positivity))
      (by positivity))
  simpa only [Finset.card_univ,Fintype.card_fin] using
    local_windows he hη (by positivity : 0 ≤ 2*B) w Finset.univ hw hk

theorem cap_mild (he : 0 ≤ ε) (hη : 0 ≤ η) (hB : 0 < B)
    (hm : η + ε*(2*B)*(Module.finrank ℝ E:ℝ) + 3*ε ≤ 1/4)
    (hp : ∀ t : ℝ, ∀ T ⊆ S ∩ zone t, (∀ x ∈ T, x ≠ 0) →
      (∀ x ∈ T, ∀ y ∈ T,
        B*‖y-x‖ ≤ (Module.finrank ℝ E:ℝ)*(2*(exp 2 * ‖x‖))) → Local F ε η T) :
    Chain.MildSpeed S F (1+ε) := by
  have hn : 0 ≤ η + ε*(2*B)*(Module.finrank ℝ E:ℝ) := by positivity
  exact local_mild he hn hm fun t => local_cap he hη hB (by linarith only [hn,hm]) (hp t)

end UniqueCFT.Rigidity.Velocity.Shell
end
