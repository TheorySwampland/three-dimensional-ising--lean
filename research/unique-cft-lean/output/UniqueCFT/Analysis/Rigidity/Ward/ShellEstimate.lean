module

public import UniqueCFT.Analysis.Rigidity.Ward.ShellTest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform local expansion can be integrated on the shrinking
shell. The remainder gains three further powers from the Jacobian. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward.ShellTest

open Filter MeasureTheory Set
open scoped Topology

variable {X α V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {w : Position → ℝ} {r ε : ℝ} {S : Set X}
    {f : X → Position → V} {F : α → X → Position → V}
    {s : Finset α} {M : ℕ}

theorem small (hw : ShellTest w) (hr : r ∈ Ioo 0 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ tsupport w, 0 < ‖r^n • z‖ ∧ ‖r^n • z‖ < ε := by
  obtain ⟨B,hB⟩ := hw.compact.isCompact.isBounded.exists_norm_le
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).mul_const B
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn z hz
  refine ⟨norm_pos_iff.mpr (smul_ne_zero (pow_ne_zero n hr.1.ne') (hw.nonzero hz)),?_⟩
  rw [norm_smul_of_nonneg (pow_nonneg hr.1.le _)]
  exact (mul_le_mul_of_nonneg_left (hB z hz) (pow_nonneg hr.1.le _)).trans_lt hn

theorem estimate (hw : ShellTest w) (hr : r ∈ Ioo 0 1) (hε : 0 < ε)
    (hf : ∀ x ∈ S, ContinuousOn (f x) {z | 0 < ‖z‖ ∧ ‖z‖ < ε})
    (hg : ∀ a ∈ s, ∀ x ∈ S, ContinuousOn (F a x) {z | z ≠ 0})
    {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ x ∈ S, ∀ z : Position, 0 < ‖z‖ → ‖z‖ < ε →
      ‖f x z - ∑ a ∈ s, F a x z‖ ≤ C*‖z‖^M) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ x ∈ S,
      ‖(r^n)^3 • (∫ z, w z • f x (r^n • z)) -
        ∑ a ∈ s, (r^n)^3 • ∫ z, w z • F a x (r^n • z)‖ ≤ D*(r^n)^(M+3) := by
  obtain ⟨B,hB,hb⟩ := hw.compact.isCompact.isBounded.exists_pos_norm_le
  obtain ⟨A,hA,ha⟩ := hw.bound (V := V)
  refine ⟨A*C*B^M,by positivity,?_⟩
  filter_upwards [hw.small hr hε] with n hn x hx
  have hp := pow_pos hr.1 n
  have h₁ : Integrable (fun z => w z • f x (r^n • z)) :=
    hw.integrable ((hf x hx).comp
      (show Continuous (fun z : Position => r^n • z) by fun_prop).continuousOn hn)
  have h₂ (a : α) (h : a ∈ s) : Integrable (fun z => w z • F a x (r^n • z)) :=
    hw.integrable (hw.scaled hp.ne' (hg a h x hx))
  have h₃ := integrable_finsetSum s h₂
  let R (z : Position) := f x (r^n • z) - ∑ a ∈ s, F a x (r^n • z)
  have hk (z : Position) (hz : z ∈ tsupport w) : ‖R z‖ ≤ C*(r^n*B)^M := by
    refine (he x hx _ (hn z hz).1 (hn z hz).2).trans ?_
    rw [norm_smul_of_nonneg hp.le]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (hb z hz) hp.le) _) hC
  have hv := ha R _ (by positivity : 0 ≤ C*(r^n*B)^M) hk
  simp only [R,smul_sub,Finset.smul_sum] at hv
  rw [integral_sub h₁ h₃,integral_finsetSum _ h₂] at hv
  rw [← Finset.smul_sum,← smul_sub,norm_smul_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq ?_
  rw [pow_add,mul_pow]
  ring

end UniqueCFT.Rigidity.Ward.ShellTest
end
