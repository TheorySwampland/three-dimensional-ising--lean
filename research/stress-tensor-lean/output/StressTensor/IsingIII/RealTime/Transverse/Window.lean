module

public import StressTensor.IsingIII.RealTime.Average.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The sign and support of the average seen from a moving stress
insertion. A plane at s transported by the negative orbit at v has
relative time t - s + v in the frame of a stress at t. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Transverse

open Filter MeasureTheory
open scoped ContDiff Topology

def shiftTest (t s : ℝ) (χ : ℝ → ℝ) (τ : ℝ) : ℝ := χ (τ - (t-s))

variable {t s g d : ℝ} {χ : ℝ → ℝ}

theorem shiftTest_continuous (t s : ℝ) (hχ : Continuous χ) :
    Continuous (shiftTest t s χ) :=
  hχ.comp (continuous_id.sub continuous_const)

theorem shiftTest_smooth (t s : ℝ) {n : WithTop ℕ∞} (hχ : ContDiff ℝ n χ) :
    ContDiff ℝ n (shiftTest t s χ) :=
  hχ.comp (contDiff_id.sub contDiff_const)

theorem shiftTest_compact (t s : ℝ) (hχ : HasCompactSupport χ) :
    HasCompactSupport (shiftTest t s χ) :=
  hχ.comp_homeomorph (Homeomorph.subRight (t-s))

theorem mem_shiftTest {τ : ℝ} :
    τ ∈ tsupport (shiftTest t s χ) ↔ τ - (t-s) ∈ tsupport χ := by
  change τ ∈ tsupport (χ ∘ ⇑(Homeomorph.subRight (t-s))) ↔ _
  rw [tsupport_comp_eq_preimage]
  rfl

theorem shift_margin (hd : |t-s| + g < d) {v : ℝ} (hv : |v| < g) :
    |t-s+v| < d := (abs_add_le _ _).trans_lt (by linarith only [hd,hv])

theorem shiftTest_support (hd : |t-s| + g < d) (hχ : ∀ v ∈ tsupport χ, |v| < g) :
    ∀ τ ∈ tsupport (shiftTest t s χ), |τ| < d := by
  intro τ hτ
  simpa only [add_sub_cancel] using shift_margin hd (hχ _ (mem_shiftTest.mp hτ))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {X B : E →L[ℂ] E} (hX : X = U.U s * B * U.U (-s))

include hX

theorem shift_apply (t v : ℝ) (x : E) :
    U.U (-(t-s+v)) (B (U.U (t-s+v) x)) =
      U.U (-t) (U.U (-v) (X (U.U v (U.U t x)))) := by
  have hg (a b : ℝ) (x : E) : U.U a (U.U b x) = U.U (a+b) x := by
    rw [U.add, ContinuousLinearMap.comp_apply]
  rw [hX]
  change _ = U.U (-t) (U.U (-v) (U.U s (B (U.U (-s) (U.U v (U.U t x))))))
  rw [hg, hg, hg, hg, show -t + -v + s = -(t-s+v) by ring,
    show -s + v + t = t-s+v by ring]

theorem shift_operator (t v : ℝ) :
    U.U (-(t-s+v)) * B * U.U (t-s+v) =
      U.U (-t) * (U.U (-v) * X * U.U v) * U.U t :=
  ContinuousLinearMap.ext (shift_apply hX t v)

theorem shift_average (t : ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ) (x : E) :
    Average.op U B (shiftTest_continuous t s hχ) (shiftTest_compact t s hc) x =
      U.U (-t) (Average.op U X hχ hc (U.U t x)) := by
  rw [Average.op_apply, Average.op_apply,
    ← (U.U (-t)).integral_comp_comm (Average.integrable U X hχ hc _)]
  conv_lhs => rw [← integral_add_right_eq_self _ (t-s)]
  apply integral_congr_ae
  refine Eventually.of_forall fun v => ?_
  dsimp only [shiftTest]
  rw [add_sub_cancel_right, add_comm v (t-s), shift_apply hX,
    ContinuousLinearMap.map_smul_of_tower]

end StressTensor.IsingIII.RealTime.Transverse
end
