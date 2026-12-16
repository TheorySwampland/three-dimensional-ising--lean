module

public import UniqueCFT.Entropy.Purification.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Passing from a weighted row to the variational problem with unit
or prescribed reference weight. Subtraction is performed before changing variables
so each integral is well defined on the full positive half-line. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Set MeasureTheory

theorem row_rescale {p q : ℝ} (hq : 0 ≤ q) {f G : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hz : q = 0 → p = 0 ∧ ∀ t : ℝ, 0 < t → f t = 0)
    (he : ∀ t : ℝ, 0 < t → G t = q * (f (q * t) + p / (1 + q * t))) :
    IntegrableOn (fun t => G t - p / (1+t)) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), G t - p / (1+t)) =
      (∫ t in Ioi (0 : ℝ), f t) + p * Real.log q := by
  rcases hq.eq_or_lt with h | hq
  · obtain ⟨hp, h₀⟩ := hz h.symm
    have hv : EqOn (fun t => G t - p / (1+t)) (fun _ => 0) (Ioi (0 : ℝ)) :=
      fun t ht => by simp [he t ht, hp, h.symm]
    have hu : EqOn f (fun _ => 0) (Ioi (0 : ℝ)) := fun t ht => h₀ t ht
    rw [setIntegral_congr_fun measurableSet_Ioi hv, setIntegral_congr_fun measurableSet_Ioi hu]
    exact ⟨integrableOn_zero.congr_fun hv.symm measurableSet_Ioi, by simp [hp]⟩
  let h (s : ℝ) := f s - p * (1 / (q+s) - 1 / (1+s))
  have hi : IntegrableOn h (Ioi 0) := hf.sub ((Kosaki.integrableOn_sub hq).const_mul p)
  have hi' : IntegrableOn (fun t => q * h (q*t)) (Ioi 0) :=
    ((integrableOn_Ioi_comp_mul_left_iff h 0 hq).mpr (by rwa [mul_zero])).const_mul q
  have hh : EqOn (fun t => G t - p / (1+t)) (fun t => q * h (q*t)) (Ioi (0 : ℝ)) := by
    intro t ht
    have ht' := mem_Ioi.mp ht
    simp only [he t ht', h]
    rw [show q+q*t = q*(1+t) by ring]
    field_simp
    ring
  refine ⟨hi'.congr_fun hh.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hh, integral_const_mul,
    ← smul_eq_mul, integral_comp_mul_left_Ioi' h 0 hq, mul_zero]
  unfold h
  rw [MeasureTheory.integral_sub hf ((Kosaki.integrableOn_sub hq).const_mul p),
    integral_const_mul, Kosaki.integral_sub hq, mul_neg, sub_neg_eq_add]

end UniqueCFT.Entropy.PulseWord.Algebra
end
