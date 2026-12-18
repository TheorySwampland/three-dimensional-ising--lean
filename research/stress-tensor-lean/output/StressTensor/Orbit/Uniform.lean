module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An explicit uniform tail estimate. The bound may depend on the
required accuracy and the functions may be unbounded near a collision. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open Filter MeasureTheory
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    {F G : ℕ → X → ℝ} {D : ℝ}

def Tail (ρ : Measure X) (F : ℕ → X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
    ∃ g : X → ℝ, Integrable g ρ ∧ (∀ x, 0 ≤ g x) ∧ (∫ x, g x ∂ρ) ≤ ε ∧
      ∀ᵐ x ∂ρ, |F n x| ≤ B + g x

theorem Tail.zero (ρ : Measure X) : Tail ρ (fun _ _ => 0) := by
  intro ε hε
  refine ⟨0,le_rfl,Eventually.of_forall fun _ => ⟨fun _ => 0,integrable_zero _ _ _,fun _ => le_rfl,?_,?_⟩⟩
  · simpa only [integral_zero] using hε.le
  · simp

theorem Tail.mono (h : Tail ρ G) (hle : ∀ᶠ n in atTop, ∀ᵐ x ∂ρ, |F n x| ≤ |G n x|) :
    Tail ρ F := by
  intro ε hε
  obtain ⟨B,hB,hb⟩ := h ε hε
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,hle] with n hn hu
  obtain ⟨g,hg,hg0,hi,hm⟩ := hn
  exact ⟨g,hg,hg0,hi,hu.and hm |>.mono fun _ hx => hx.1.trans hx.2⟩

theorem Tail.add (hf : Tail ρ F) (hg : Tail ρ G) :
    Tail ρ (fun n x => F n x + G n x) := by
  intro ε hε
  obtain ⟨A,hA,ha⟩ := hf _ (half_pos hε)
  obtain ⟨B,hB,hb⟩ := hg _ (half_pos hε)
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [ha,hb] with n hn hm
  obtain ⟨f,hf',hf0,hi,hf⟩ := hn
  obtain ⟨g,hg',hg0,hj,hg⟩ := hm
  refine ⟨fun x => f x + g x, hf'.add hg', fun x => add_nonneg (hf0 x) (hg0 x), ?_, ?_⟩
  · rw [integral_add hf' hg']
    exact (add_le_add hi hj).trans_eq (add_halves ε)
  filter_upwards [hf,hg] with x hx hy
  exact (abs_add_le _ _).trans ((add_le_add hx hy).trans_eq (add_add_add_comm _ _ _ _))

theorem Tail.neg (hf : Tail ρ F) : Tail ρ (fun n x => -F n x) :=
  hf.mono (by simp)

theorem Tail.sub (hf : Tail ρ F) (hg : Tail ρ G) :
    Tail ρ (fun n x => F n x - G n x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Tail.const_mul (hf : Tail ρ F) (c : ℝ) : Tail ρ (fun n x => c * F n x) := by
  by_cases hc : c = 0
  · simpa only [hc,zero_mul] using Tail.zero ρ
  intro ε hε
  obtain ⟨B,hB,hb⟩ := hf _ (div_pos hε (abs_pos.mpr hc))
  refine ⟨|c| * B,by positivity,?_⟩
  filter_upwards [hb] with n hn
  obtain ⟨f,hi,hf0,hε',h⟩ := hn
  refine ⟨fun x => |c| * f x, hi.const_mul _, fun x => mul_nonneg (abs_nonneg _) (hf0 x), ?_, ?_⟩
  · rw [integral_const_mul]
    exact (le_div_iff₀' (abs_pos.mpr hc)).mp hε'
  filter_upwards [h] with x hx
  rw [abs_mul, ← mul_add]
  exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

theorem Tail.sum {I : Type*} (s : Finset I) (f : I → ℕ → X → ℝ)
    (hf : ∀ i, Tail ρ (f i)) : Tail ρ (fun n x => ∑ i ∈ s, f i n x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Tail.zero ρ
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (hf i).add ih

variable [IsFiniteMeasure ρ]

theorem Tail.tendsto_zero (hf : Tail ρ F)
    (hm : ∀ n, AEStronglyMeasurable (F n) ρ)
    (ht : ∀ᵐ x ∂ρ, Tendsto (fun n => F n x) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, F n x ∂ρ) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨B,hB,hb⟩ := hf _ (half_pos (half_pos hε))
  let b (n : ℕ) (x : X) := min |F n x| B
  have hm' (n) : AEStronglyMeasurable (b n) ρ :=
    by simpa only [b, Real.norm_eq_abs] using ((hm n).aemeasurable.norm.min (aemeasurable_const (b := B))).aestronglyMeasurable
  have hc (n x) : ‖b n x‖ ≤ B := by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ b n x from le_min (abs_nonneg _) hB)]
    exact min_le_right _ _
  have hlim : Tendsto (fun n => ∫ x, b n x ∂ρ) atTop (𝓝 (∫ _, (0 : ℝ) ∂ρ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => B) hm'
      (integrable_const B) (fun n => Eventually.of_forall (hc n))
    filter_upwards [ht] with x hx
    simpa only [b,abs_zero,min_eq_left hB] using hx.abs.min (tendsto_const_nhds (x := B))
  rw [integral_zero] at hlim
  filter_upwards [hb,hlim.eventually_lt_const (half_pos hε)] with n hn hl
  obtain ⟨g,hg,hg0,hgi,hbd⟩ := hn
  have hi := (integrable_const B).mono' (hm' n) (Eventually.of_forall (hc n))
  rw [dist_zero_right]
  refine (norm_integral_le_of_norm_le (hi.add hg) ?_).trans_lt ?_
  · filter_upwards [hbd] with x hx
    simp only [Pi.add_apply, Real.norm_eq_abs, b]
    rw [← min_add_add_right]
    exact le_min (le_add_of_nonneg_right (hg0 x)) hx
  simp only [Pi.add_apply,integral_add hi hg]
  linarith

end StressTensor.Orbit
end
