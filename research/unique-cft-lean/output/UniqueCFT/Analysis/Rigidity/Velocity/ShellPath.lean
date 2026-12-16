module

public import UniqueCFT.Analysis.Rigidity.Velocity.ShellBlend
public import UniqueCFT.Analysis.Rigidity.Chain.Relax
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! Localization of pathwise monotonicity to shells of bounded
radial ratio, with no dependence on the number of points or shells. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Shell

open Set Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {η ε A : ℝ} {x y u v : E} {S : Set E}
    {n : ℕ} {p : ℕ → E}

def Path (F : E → ℝ) (ε η : ℝ) (S : Set E) (n : ℕ) (p : ℕ → E) : Prop :=
  ∃ U : ℕ → E, (∀ i ≤ n, p i ∈ S → Near F ε (p i) (U i)) ∧
    ∀ i < n, p i ∈ S → p (i+1) ∈ S → Good η (p i) (p (i+1)) (U i) (U (i+1))

theorem glue (h : 0 ≤ η) (he : 0 ≤ ε) (w : E → ℝ)
    (hw : ∀ x ∈ S, ∀ y ∈ S, min 1 |w y-w x| * (‖x‖+‖y‖) ≤ A*‖y-x‖)
    (hp : ∀ j : ℤ, Path F ε η (S ∩ {x | |w x-j| ≤ 1}) n p) :
    Path F ε (η+ε*A) S n p := by
  unfold Path at hp
  choose U hu hg using hp
  refine ⟨fun i => blend (w (p i)) (fun j => U j i),?_,?_⟩
  · intro i hi hx
    exact near_blend fun j hj => hu j i hi ⟨hx,hj⟩
  intro i hi hx hy
  exact good_blend h he (hw _ hx _ hy)
    (fun j hj => hu j i hi.le ⟨hx,hj⟩) (fun j hj => hu j (i+1) hi ⟨hy,hj⟩)
    (fun j hj hk => hg j i hi ⟨hx,hj⟩ ⟨hy,hk⟩)

theorem Path.mono {T : Set E} (h : Path F ε η S n p) (ht : T ⊆ S) :
    Path F ε η T n p := by
  obtain ⟨U,hu,hg⟩ := h
  exact ⟨U,fun i hi hx => hu i hi (ht hx),fun i hi hx hy => hg i hi (ht hx) (ht hy)⟩

private theorem linear_log {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    min 1 |log b-log a| * (a+b) ≤ 3*(b-a) := by
  by_cases ht : 2*a ≤ b
  · linarith only [ht,mul_le_mul_of_nonneg_right (min_le_left 1 |log b-log a|)
      (add_nonneg ha (ha.trans hab))]
  have hx : 0 < a := by linarith
  have hy := hx.trans_le hab
  have hl := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at hl
  have hk := (le_div_iff₀ hx).mp (le_sub_iff_add_le.mp hl)
  have h₁ := sub_nonneg.mpr (Real.log_le_log hx hab)
  rw [abs_of_nonneg h₁]
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (add_nonneg ha hy.le)).trans
    ((mul_le_mul_of_nonneg_left (by linarith : a+b ≤ 3*a) h₁).trans (by linarith only [hk]))

omit [InnerProductSpace ℝ E] in
theorem log_bound (x y : E) :
    min 1 |log ‖y‖-log ‖x‖| * (‖x‖+‖y‖) ≤ 3*‖y-x‖ := by
  rcases le_total ‖x‖ ‖y‖ with h|h
  · exact (linear_log (norm_nonneg _) h).trans
      (mul_le_mul_of_nonneg_left (norm_sub_norm_le _ _) (by norm_num))
  rw [abs_sub_comm,add_comm ‖x‖,norm_sub_rev]
  exact (linear_log (norm_nonneg _) h).trans
    (mul_le_mul_of_nonneg_left (norm_sub_norm_le _ _) (by norm_num))

def zone (t : ℝ) : Set E := {x | |log ‖x‖-t| ≤ 1}

omit [InnerProductSpace ℝ E] in
theorem zone_ratio {t : ℝ} (hx : x ∈ zone t) (hy : y ∈ zone t) (hx0 : x ≠ 0) :
    ‖y‖ ≤ exp 2 * ‖x‖ := by
  by_cases hy0 : y = 0
  · rw [hy0,norm_zero]
    exact mul_nonneg (exp_pos _).le (norm_nonneg _)
  have hl : log ‖y‖ ≤ 2+log ‖x‖ := by
    unfold zone at hx hy
    simp only [mem_ofPred_eq,abs_le] at hx hy
    linarith
  have he := Real.exp_le_exp.mpr hl
  rwa [Real.exp_log (norm_pos_iff.mpr hy0),Real.exp_add,
    Real.exp_log (norm_pos_iff.mpr hx0)] at he

theorem of_path (he : ε ≤ 1/2) (hη : η ≤ 1/4)
    (h : ∀ n p, (∀ i ≤ n, p i ∈ S) → Path F ε η S n p) :
    Chain.MildSpeed S F (1+ε) := by
  intro n p hp
  obtain ⟨U,hu,hg⟩ := h n p hp
  refine ⟨fun i => -U i,?_,?_⟩
  · intro i hi
    have hv := hu i hi (hp i hi)
    rw [norm_neg,inner_neg_right,map_neg]
    refine ⟨hv.size,?_,neg_nonpos.mpr hv.2⟩
    linarith only [hv.rate,mul_le_mul_of_nonneg_right he (sq_nonneg ‖p i‖)]
  intro i hi
  have hv := hg i hi (hp i hi.le) (hp (i+1) hi)
  unfold Good at hv
  rw [← neg_sub',inner_neg_right]
  linarith only [hv,mul_le_mul_of_nonneg_right hη (sq_nonneg ‖p (i+1)-p i‖)]

theorem mild (he : 0 ≤ ε) (hη : 0 ≤ η) (hm : η+3*ε ≤ 1/4)
    (h : ∀ n p, (∀ i ≤ n, p i ∈ S) → ∀ t : ℝ, Path F ε η (S ∩ zone t) n p) :
    Chain.MildSpeed S F (1+ε) := by
  refine of_path (by linarith : ε ≤ 1/2) (by linarith : η+ε*3 ≤ 1/4) ?_
  intro n p hp
  exact glue hη he (fun x => log ‖x‖) (fun x _ y _ => log_bound x y)
    (fun i => h n p hp i)

end UniqueCFT.Rigidity.Velocity.Shell
end
