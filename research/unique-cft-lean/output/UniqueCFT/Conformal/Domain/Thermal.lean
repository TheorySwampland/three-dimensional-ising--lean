module

public import UniqueCFT.Conformal.Domain.Difference
public import UniqueCFT.Conformal.Domain.Exponential
public import UniqueCFT.Conformal.Domain.Resolution

/-! Heat tails imply modular regularity of real-time windows. The
Hamiltonian and the modular generator are not assumed to commute. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open MeasureTheory Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {U : OneParameterUnitaryGroup E} {M : ModularAction E}

/-- The localized two-sided modular heat tail, tested at the frequencies
needed for the graph estimate. The exponent is cubic in the heat time,
as obtained by propagation in three independent future directions. -/
def ThermalTail (P : Resolution M) (S : Heat U) (f : ℝ → ℝ) (h : ℝ) (x : E)
    (B c : ℝ) : Prop :=
  ∀ n : ℕ, ∀ s ∈ tsupport f, ∀ u : ℝ, 0 < u → u ≤ 1 →
    ‖P.high n (S.T (h * u) (U.U (h * s) x))‖ ≤ 2 * B * Real.exp (-(c * u^3 * 16^n))

/-- The constants only depend on the window shape and the exponential
rate, not on the width or the original local observable. -/
def tailCost (c : ℝ) (f : ℝ → ℝ) : ℝ :=
  62 * (∫ s : ℝ, |f s|) * heatCost c + ∫ s : ℝ, |iteratedDeriv 5 f s|

def modularCost (c : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ s : ℝ, |f s|) + 32 * tailCost c f

variable {P : Resolution M} {S : Heat U} {f : ℝ → ℝ} {h B c : ℝ} {x : E}

theorem ThermalTail.sample (ht : ThermalTail P S f h x B c)
    (hf : Continuous f) (hc : HasCompactSupport f) (hB : 0 ≤ B) (hc₀ : 0 < c)
    (n : ℕ) {k : ℕ} (hk : 0 < k) (hk' : k ≤ 5) :
    ‖P.high n (S.T (k * (h * heatWidth n)) (window U f h x))‖ ≤
      (∫ s : ℝ, |f s|) * (2 * B * (heatCost c * (1/32 : ℝ)^n)) := by
  rw [mul_left_comm (k : ℝ)]
  refine norm_test_window ((P.high n).comp (S.T (h * (k * heatWidth n)))) hf hc ?_
  intro s hs
  have hu : 0 < (k : ℝ) * heatWidth n := mul_pos (by positivity) (heatWidth_pos n)
  exact (ht n s hs _ hu (heat_sample_le hk' n)).trans
    (mul_le_mul_of_nonneg_left (heat_exp_le hc₀ hk n) (by positivity))

/-- The fifth heat difference controls the missing zero-time term.
The other terms are estimated separately at strictly positive heat times. -/
theorem ThermalTail.window_tail (ht : ThermalTail P S f h x B c)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hh : 0 < h) (hx : ‖x‖ ≤ B) (hc₀ : 0 < c) :
    P.Tail (tailCost c f * B) (window U f h x) := by
  intro n
  have hB := (norm_nonneg _).trans hx
  have hu := heatWidth_pos n
  refine (S.norm_test_le (P.high n) (mul_nonneg hh.le hu.le) 5
    (fun _ hk hk' => ht.sample hf.continuous hc hB hc₀ n hk hk')).trans ?_
  have hd := (P.contract n _).trans (S.norm_difference_window hh hu.le 5 hf hc x)
  have ha : 0 ≤ ∫ s : ℝ, |iteratedDeriv 5 f s| := integral_nonneg fun _ => abs_nonneg _
  have he := mul_le_mul
    (mul_le_mul_of_nonneg_right (heatWidth_fifth n) ha) hx (norm_nonneg _) (by positivity)
  exact (add_le_add_right (hd.trans he) _).trans_eq (by unfold tailCost; ring)

/-- The real-time average lies in the modular generator domain with a
uniform bound at the same geometric scale. -/
theorem ThermalTail.modular_window (ht : ThermalTail P S f h x B c)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hh : 0 < h) (hx : ‖x‖ ≤ B) (hc₀ : 0 < c) :
    M.DifferentiableVector (window U f h x) ∧
      ‖M.J (window U f h x)‖ ≤ modularCost c f * B := by
  have htail := ht.window_tail hf hc hh hx hc₀
  have hw := (norm_window U f h x).trans
    (mul_le_mul_of_nonneg_left hx (integral_nonneg fun _ => abs_nonneg _))
  exact ⟨htail.graph.1, htail.norm_le.trans
    ((add_le_add_left hw _).trans_eq (by unfold modularCost; ring))⟩

end UniqueCFT.Diamond.Domain
end
