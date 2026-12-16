module

public import UniqueCFT.Analysis.Rigidity.Velocity.Circuit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Select an exact amount of one sign from a family of horizontal
charges. Only a single fractional weight is needed on that side. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι E Y J : Type*} [Fintype ι] [Fintype J]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P : E →ₗ[ℝ] Y} {L : E →ₗ[ℝ] ℝ} {K : ℝ}


private theorem side (g : J → ℝ) :
    ∃ s : Finset J, (∑ i, |g i|) ≤ 2*(∑ i ∈ s, |g i|) ∧
      |∑ i ∈ s, g i| = ∑ i ∈ s, |g i| := by
  let p (i : J) := 0 ≤ g i
  let s := univ.filter p
  let t := univ.filter fun i => ¬p i
  have h : (∑ i ∈ s, |g i|) + (∑ i ∈ t, |g i|) = ∑ i, |g i| :=
    sum_filter_add_sum_filter_not univ p _
  rcases le_total (∑ i ∈ t, |g i|) (∑ i ∈ s, |g i|) with he | he
  · refine ⟨s,by linarith only [he,h],?_⟩
    have hs (i) (hi : i ∈ s) : 0 ≤ g i := (mem_filter.mp hi).2
    rw [abs_of_nonneg (sum_nonneg hs)]
    exact sum_congr rfl fun i hi => (abs_of_nonneg (hs i hi)).symm
  refine ⟨t,by linarith only [he,h],?_⟩
  have ht (i) (hi : i ∈ t) : g i ≤ 0 := le_of_not_ge (fun h => (mem_filter.mp hi).2 h)
  rw [abs_of_nonpos (sum_nonpos ht),← sum_neg_distrib]
  exact sum_congr rfl fun i hi => (abs_of_nonpos (ht i hi)).symm

theorem select_charge (g : J → ℝ) {r : ℝ} (hr : 0 < r)
    (h : 2*r ≤ ∑ i, |g i|) :
    ∃ t : J → ℝ, (∀ i, t i ∈ Set.Icc (0:ℝ) 1) ∧
      (∑ i, t i * |g i|) = r ∧ |∑ i, t i * g i| = r := by
  obtain ⟨s,hs,he⟩ := side g
  let d := ∑ i ∈ s, |g i|
  have hd : r ≤ d := by unfold d; linarith only [h,hs]
  have hp := hr.trans_le hd
  let t (i : J) := if i ∈ s then r/d else 0
  have h₀ := div_nonneg hr.le hp.le
  have ht (f : J → ℝ) : ∑ i, t i * f i = (r/d) * ∑ i ∈ s, f i := by
    simp only [t,ite_mul,zero_mul,← sum_filter,show univ.filter (fun i => i ∈ s) = s by ext; simp,mul_sum]
  refine ⟨t,fun i => ?_,?_,?_⟩
  · unfold t
    split
    · exact ⟨h₀,(div_le_one hp).mpr hd⟩
    exact ⟨le_rfl,zero_le_one⟩
  · rw [ht]
    exact div_mul_cancel₀ _ hp.ne'
  rw [ht,abs_mul,abs_of_nonneg h₀,he]
  exact div_mul_cancel₀ _ hp.ne'

end UniqueCFT.Rigidity.Velocity.Circuit
end
