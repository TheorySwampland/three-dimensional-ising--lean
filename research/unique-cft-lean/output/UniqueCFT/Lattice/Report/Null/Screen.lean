module

public import UniqueCFT.Lattice.Report.Null.Atom
public import UniqueCFT.Lattice.Report.Null.Cut
import Mathlib.Tactic.Positivity

/-! A bounded posterior with small sensitivity to the inner letters
can be frozen on the inner box. Its remaining exterior pairing tests
the resampled reading, uniformly over the number of exterior sites. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D MeasureTheory Filter
open scoped Classical

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {m : Measure (Site → A)}
    [IsProbabilityMeasure m] [m.IsOpenPosMeasure]
    {Q : Site → (Site → A) → Law A} {a : A} {S T : Finset Site}
    {f g : (Site → A) → ℝ} {B C D E q : ℝ}

theorem Lawful.screen (h : Lawful m Q a) (hf : Continuous f) (ht : ∀ x, |f x| ≤ D)
    (hg : Reads S g) (hv : ∀ x, |g x| ≤ B) (hq : 0 < q)
    (he : ∀ x y, (∀ j ∉ T, x j = y j) → q * |g x - g y| ≤ E)
    (hc : ∀ x, q * |resample Q a T f x| ≤ C) :
    q * |∫ x, g x * f x ∂m| ≤ E*D + B*C := by
  let _ : Nonempty A := ⟨a⟩
  let z := fun x : Site → A => g (fun i => if i ∈ T then a else x i)
  have hz : Reads (S \ T) z := by
    intro x y hxy
    refine hg _ _ (fun i hi => ?_)
    by_cases ht : i ∈ T
    · simp only [ite_eq_left ht]
    simp only [ite_eq_right ht,hxy i (Finset.mem_sdiff.mpr ⟨hi,ht⟩)]
  have hn : Disjoint (S \ T) T :=
    Finset.disjoint_left.mpr fun _ hi => (Finset.mem_sdiff.mp hi).2
  have hi : Integrable (fun x => g x * f x) m := integrable_reading m (hg.continuous.mul hf)
  have hj : Integrable (fun x => f x * z x) m := integrable_reading m (hf.mul hz.continuous)
  have hu : q * |(∫ x, g x * f x ∂m) - ∫ x, f x * z x ∂m| ≤ E*D := by
    rw [←integral_sub hi hj,←Real.norm_eq_abs,←le_div_iff₀' hq]
    have ht' : Integrable (fun _ : Site → A => E*D/q) m := integrable_const _
    refine (norm_integral_le_of_norm_le ht' ?_).trans_eq (by simp)
    filter_upwards with x
    rw [Real.norm_eq_abs,mul_comm (f x),← sub_mul,abs_mul,le_div_iff₀' hq,←mul_assoc]
    have he' : q * |g x - z x| ≤ E :=
      he x (fun i => if i ∈ T then a else x i) fun i hi => (ite_eq_right hi).symm
    exact mul_le_mul he' (ht x) (abs_nonneg _) ((mul_nonneg hq.le (abs_nonneg _)).trans he')
  have hw : q * |∫ x, f x * z x ∂m| ≤ B*C := by
    rw [h.exterior_integral hn hf hz,←Real.norm_eq_abs,←le_div_iff₀' hq]
    have ht' : Integrable (fun _ : Site → A => B*C/q) m := integrable_const _
    refine (norm_integral_le_of_norm_le ht' ?_).trans_eq (by simp)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul,le_div_iff₀' hq,mul_comm _ |z x|,mul_left_comm]
    exact mul_le_mul (show |z x| ≤ B from hv _) (hc x) (mul_nonneg hq.le (abs_nonneg _))
      ((abs_nonneg _).trans (hv x))
  have hb : ∀ v w : ℝ, |v| ≤ |v-w| + |w| :=
    fun v w => by simpa only [sub_add_cancel] using abs_add_le (v-w) w
  refine (mul_le_mul_of_nonneg_left (hb _ (∫ x, f x * z x ∂m)) hq.le).trans ?_
  rw [mul_add]
  exact add_le_add hu hw

variable {F : ℕ → (Site → A) → ℝ} {b : ℕ → ℝ}

omit [MeasurableSpace A] [MeasurableSingletonClass A] [DiscreteTopology A] in
theorem invisible_cut (hb : ∀ j x, |F j x| ≤ b j)
    (hs : ∀ p : ℕ, Summable (fun j : ℕ => (1+(j:ℝ))^p * b j))
    (hi : (fun x => ∑' j, F j x) ∈ invisible Q a) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ x, (1+(k:ℝ))^d *
      |resample Q a (box k) (truncation F k) x| ≤ C := by
  obtain ⟨B,hB,hb'⟩ := (invisible_iff.mp hi).2 d
  let D := 41^d * ∑' j : ℕ, (1+(j:ℝ))^d * b j
  have hp (j) : 0 ≤ b j := (abs_nonneg _).trans (hb j (fun _ => a))
  have hD : 0 ≤ D := mul_nonneg (by positivity)
    (tsum_nonneg fun j => mul_nonneg (by positivity) (hp j))
  refine ⟨B+D,add_nonneg hB hD,fun k x => ?_⟩
  have hq : 0 < (1+(k:ℝ))^d := by positivity
  let t := fun y => ∑' j, F j y
  have ht : |resample Q a (box k) (t - truncation F k) x| ≤ D / (1+(k:ℝ))^d :=
    resample_le (fun y => (le_div_iff₀' hq).mpr (rapid_tail hb hs d k y))
  rw [map_sub,Pi.sub_apply] at ht
  have hx : ∀ v w : ℝ, |w| ≤ |v| + |v-w| :=
    fun v w => by simpa only [sub_sub_cancel] using abs_sub v (v-w)
  refine (mul_le_mul_of_nonneg_left (hx (resample Q a (box k) t x) _) hq.le).trans ?_
  rw [mul_add]
  exact add_le_add (hb' k x) ((le_div_iff₀' hq).mp ht)

end UniqueCFT.Report.Null
end
