module

public import UniqueCFT.Analysis.Rigidity.Velocity.ShellDual
public import UniqueCFT.Analysis.Rigidity.Velocity.ShellCluster
public import UniqueCFT.Analysis.Rigidity.Velocity.ShellFiniteLog
public import UniqueCFT.Analysis.Rigidity.Velocity.MildUnit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Normalize the purely edge-and-gradient obstruction by its work
against the positions. All short lists in the obstructed cluster
then use the very same logarithmic reference radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Shell

open Set Finset Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} {p : ℕ → E} {n m : ℕ} {ε η δ : ℝ} {S : Set E}

structure Charge (F : E → ℝ) (ε η : ℝ) (n : ℕ) (p : ℕ → E) (l b : ℕ → ℝ) : Prop where
  edge : ∀ i, 0 ≤ l i
  stop : ∀ i, n ≤ i → l i = 0
  test : ∀ i, 0 ≤ b i
  last : ∀ i, n < i → b i = 0
  unit : -(∑ i ∈ range (n+1), ⟪force F p l b 0 i,p i⟫) = 1
  bound : ε*defect F p l b 0 n + η*(∑ i ∈ range n, l i*‖p (i+1)-p i‖^2) < 1

theorem path_unit (he : 0 ≤ ε) (hη : 0 ≤ η) (h : ¬Path F ε η S n p) :
    ∃ l b, Charge F ε η n p l b := by
  obtain ⟨l,b,hℓ,hl,hb,hb',hd⟩ := path_dual he h
  let A := -(∑ i ∈ range (n+1), ⟪force F p l b 0 i,p i⟫)
  have hA : 0 < A := lt_of_le_of_lt (add_nonneg
    (mul_nonneg he defect_nonneg)
    (mul_nonneg hη (sum_nonneg fun i _ => mul_nonneg (hℓ i) (sq_nonneg _)))) hd
  have hc := inv_pos.mpr hA
  refine ⟨A⁻¹ • l,A⁻¹ • b,fun i => mul_nonneg hc.le (hℓ i),?_,
    fun i => mul_nonneg hc.le (hb i),?_,?_,?_⟩
  · intro i hi
    simp only [Pi.smul_apply,hl i hi,smul_zero]
  · intro i hi
    simp only [Pi.smul_apply,hb' i hi,smul_zero]
  · rw [← show A⁻¹ • (0:ℕ → ℝ) = 0 from smul_zero _]
    simp only [force_scale,real_inner_smul_left,← mul_sum,← mul_neg]
    exact inv_mul_cancel₀ hA.ne'
  rw [← show A⁻¹ • (0:ℕ → ℝ) = 0 from smul_zero _,defect_scale F p l b 0 hc.le n]
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
  rw [mul_left_comm ε,mul_left_comm η,← mul_add]
  exact (mul_lt_mul_of_pos_left hd hc).trans_eq (inv_mul_cancel₀ hA.ne')

theorem charged_cluster (m : ℕ) (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0)
    (hn : ∀ x, 0 ≤ F x) (hδ : δ ∈ Ioc (0:ℝ) (1/2)) (he : 0 < ε) :
    ∃ r > (0:ℝ), ∀ {S : Set E}, S ⊆ closedBall 0 r →
      ¬Chain.MildSpeed S F 2 →
      ∃ (n : ℕ) (p : ℕ → E) (l b : ℕ → ℝ),
        (∀ i ≤ n, p i ∈ S ∧ p i ≠ 0) ∧
        (∀ i ≤ n, ∀ j ≤ n, ‖p j-p i‖ ≤ δ*‖p i‖) ∧
        Charge F (tolerance (Module.finrank ℝ E)*δ) (1/8) n p l b ∧
        Calibrated F m ε (p 0) ∧
        ∀ q : Fin m → E, ∃ i ≤ n, p i ∉ Set.range q := by
  obtain ⟨r,hr,hs⟩ := cluster_failure m hF hz hn
    (show δ ∈ Ioc (0:ℝ) 1 from ⟨hδ.1,hδ.2.trans (by norm_num)⟩)
  obtain ⟨R,hR,hk⟩ := calibrated m hF hz hn he
  refine ⟨min r R,lt_min hr hR,?_⟩
  intro S hS hf
  obtain ⟨n,p,hp,hd,ht,hq⟩ := hs
    (hS.trans (closedBall_subset_closedBall (min_le_left _ _))) hf
  obtain ⟨l,b,hu⟩ := path_unit (mul_pos (tolerance_pos _) hδ.1).le (by norm_num) ht
  have h₀ := hp 0 (Nat.zero_le _)
  exact ⟨n,p,l,b,hp,hd,hu,hk _ h₀.2
    ((mem_closedBall_zero_iff.mp (hS h₀.1)).trans (min_le_right _ _)),hq⟩

end UniqueCFT.Rigidity.Velocity.Shell
end
