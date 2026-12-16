module

public import UniqueCFT.Entropy.Pulse.Short.Path
public import UniqueCFT.Entropy.Pulse.Short.Budget
public import UniqueCFT.Geometry.Pulse.Short.Flat
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common shorter rail compares two small perturbations of the flat
configuration. All observed changes vanish on the physical shoulders. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra
open Filter Set
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {R : ℝ}
open Geometry.Pulse.Short PulseWord MeasureTheory

private theorem shoulder {L ρ m x : ℝ} {f : ℝ → ℝ}
    (h : ∀ y, depth L y ≤ m → f y = 0) (hp : ρ ≤ m)
    (hx : x ∈ tsupport f) : ρ ≤ depth L x := by
  have hc : Continuous (depth L) := continuous_id.min (continuous_const.sub continuous_id)
  have he : Function.support f ⊆ {y | ρ ≤ depth L y} :=
    fun y hy => le_of_not_gt fun h' => hy (h y (h'.le.trans hp))
  exact closure_minimal he (isClosed_le continuous_const hc) hx

private theorem area {L B : ℝ} {f : ℝ → ℝ} (hl : 0 ≤ L)
    (hf : ∀ x, 0 ≤ f x) (ho : ∀ x, x ∉ Ioo 0 L → f x = 0)
    (hb : ∀ x ∈ Ioo 0 L, f x ≤ B) : (∫ x, f x) ≤ L*B := by
  have hi : Integrable ((Ioo (0 : ℝ) L).indicator (fun _ => B)) :=
    (integrableOn_const (C := B) (by simp : volume (Ioo (0 : ℝ) L) ≠ ⊤)).integrable_indicator
      measurableSet_Ioo
  refine (integral_mono_of_nonneg (.of_forall hf) hi ?_).trans_eq ?_
  · refine .of_forall fun x => ?_
    by_cases h : x ∈ Ioo 0 L
    · rw [indicator_of_mem h]
      exact hb x h
    · rw [indicator_of_notMem h, ho _ h]
  · rw [integral_indicator_const _ measurableSet_Ioo, Measure.real_def, Real.volume_Ioo,
      sub_zero, ENNReal.toReal_ofReal hl, smul_eq_mul]

variable [TopologicalSpace.SeparableSpace H] {r : RailSchedule N Ω R}
    {v : Vacuum Ω} {G : ℝ → ℝ} {L ε ρ m B : ℝ}
    {i j : Rails.GuardedPair (2*R) L}

theorem Budget.short_cost (b : Budget r v G) (d : Tracks i.val ε m)
    (hj : j ≤ i) (hp : 0 < ρ) (hw : ρ ≤ m)
    (hs : ρ ≤ 2*R) (hn : ρ^2 ≤ (2*R)*ε*(2*R)) (hρ : ∃ n : ℕ, ρ = (2*R)/2^n)
    (he : ∀ x, depth L x ≤ m → j.val.g x = i.val.g x ∧ j.val.k x = i.val.k x)
    (hb : ∀ x ∈ Ioo 0 L, i.val.g x - j.val.g x ≤ B ∧ j.val.k x - i.val.k x ≤ B) :
    ((r.windows L).family v).cost j i ≤ G ρ / ((2*R)*ρ) * (2*(L*B)) := by
  obtain ⟨n, hρ⟩ := hρ
  have ha := i.val.pos
  have he₁ : ∀ x, depth L x ≤ m → (i.val.g - j.val.g) x = 0 := fun x hx =>
    sub_eq_zero.mpr (he x hx).1.symm
  have he₂ : ∀ x, depth L x ≤ m → (j.val.k - i.val.k) x = 0 := fun x hx =>
    sub_eq_zero.mpr (he x hx).2
  have hx := b.bound hp ha ⟨n,0,by simpa using hρ⟩ j i i hj le_rfl
    (fun _ h => d.first_room hp hs hn (shoulder he₁ hw h))
    (fun _ h => d.swap.first_room hp hs hn (shoulder he₂ hw h))
  refine hx.trans (mul_le_mul_of_nonneg_left ?_
    (div_nonneg (b.nonneg _) (mul_pos ha hp).le))
  rw [two_mul (L*B)]
  exact add_le_add
    (area (f := fun x => i.val.g x - j.val.g x) i.val.length (fun x => sub_nonneg.mpr (hj.1 x))
      (fun x h => by rw [i.val.g_out x h, j.val.g_out x h, sub_self]) (fun x h => (hb x h).1))
    (area (f := fun x => j.val.k x - i.val.k x) i.val.length (fun x => sub_nonneg.mpr (hj.2 x))
      (fun x h => by rw [j.val.k_out x h, i.val.k_out x h, sub_self]) (fun x h => (hb x h).2))

end UniqueCFT.Entropy.Pulse.Short
end
