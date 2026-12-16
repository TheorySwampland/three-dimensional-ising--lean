module

public import UniqueCFT.Conformal.Domain.HigherSample

/-! An arbitrary-order modular derivative bound for real time windows.
No commutation between the modular cutoff and heat evolution is used.
The cost depends on the order and shape of the window and on the
uniform rate in the two real edge boxes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.ThermalTail

open Resolution MeasureTheory Filter
open scoped Topology ContDiff

def remainder (c : ℝ) (f : ℝ → ℝ) (m : ℕ) : ℝ :=
  (2 ^ order m - 1) * (∫ s : ℝ, |f s|) * 2 * sampleCost c (order m) +
    ∫ s : ℝ, |iteratedDeriv (order m) f s|

def cost (c : ℝ) (f : ℝ → ℝ) (m : ℕ) : ℝ :=
  64^m * ((∫ s : ℝ, |f s|) + remainder c f m)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {M : ModularAction E}
    {P : Resolution M} {S : Heat U} {f : ℝ → ℝ} {h B c : ℝ} {x : E}

theorem norm_sample (ht : ThermalTail P S f h x B c)
    (hf : Continuous f) (hc : HasCompactSupport f) (hB : 0 ≤ B) (hc₀ : 0 < c)
    (m n : ℕ) {k : ℕ} (hk : 0 < k) (hk' : k ≤ order m) :
    ‖P.high n (S.T (k * (h * step (order m) n)) (window U f h x))‖ ≤
      (∫ s : ℝ, |f s|) * (2 * B * (sampleCost c (order m) * rate m ^ n)) := by
  rw [mul_left_comm (k:ℝ)]
  refine norm_test_window ((P.high n).comp (S.T (h * (k * step (order m) n)))) hf hc ?_
  intro s hs
  have hu : 0 < (k:ℝ) * step (order m) n := mul_pos (by positivity) (step_pos _ _)
  exact (ht n s hs _ hu (sample_le hk' n)).trans
    (mul_le_mul_of_nonneg_left (sample_exp hc₀ hk m n) (by positivity))

theorem higher (ht : ThermalTail P S f h x B c)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hh : 0 < h) (hx : ‖x‖ ≤ B) (hc₀ : 0 < c) (m : ℕ) :
    P.Higher m (remainder c f m * B) (window U f h x) := by
  intro n
  have hB := (norm_nonneg _).trans hx
  have hu := step_pos (order m) n
  refine (S.norm_test_le (P.high n) (mul_nonneg hh.le hu.le) (order m)
    (fun _ hk hk' => ht.norm_sample hf.continuous hc hB hc₀ m n hk hk')).trans ?_
  have hd := (P.contract n _).trans (S.norm_difference_window hh hu.le (order m) hf hc x)
  have ha : 0 ≤ ∫ s : ℝ, |iteratedDeriv (order m) f s| := integral_nonneg fun _ => abs_nonneg _
  have he := mul_le_mul (mul_le_mul_of_nonneg_right (step_power m n) ha)
    hx (norm_nonneg _) (mul_nonneg (pow_nonneg (rate_pos m).le n) ha)
  exact (add_le_add_right (hd.trans he) _).trans_eq (by unfold remainder; ring)

theorem iterate (ht : ThermalTail P S f h x B c) (hi : P.Invariant)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hh : 0 < h) (hx : ‖x‖ ≤ B) (hc₀ : 0 < c) (m : ℕ) :
    M.DifferentiableVector (M.J^[m] (window U f h x)) ∧
      ‖M.J^[m] (window U f h x)‖ ≤ cost c f m * B := by
  obtain ⟨hd,hn⟩ := (ht.higher hf hc hh hx hc₀ m).iterate hi
  have hw := (norm_window U f h x).trans
    (mul_le_mul_of_nonneg_left hx (integral_nonneg fun _ => abs_nonneg _))
  refine ⟨hd,hn.trans ?_⟩
  rw [cost,mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_left hw _) (by positivity)

end UniqueCFT.Diamond.Domain.ThermalTail
end
