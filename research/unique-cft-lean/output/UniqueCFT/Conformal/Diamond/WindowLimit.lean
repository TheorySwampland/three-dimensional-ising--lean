module

public import UniqueCFT.Conformal.Diamond.WindowAction
import Mathlib.Tactic.Abel

/-! Limits of the five contributions to the real-time variation. The
translation term is exact at every window size. Dilation and boost
errors vanish at the level of ordinary translated tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTModel.Ising3D MeasureTheory Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f : RealTest} {Δ : ℝ}

/-- The divergence identity transfers the exact test variation to the
same fixed window, without taking a limit of its derivatives. -/
theorem Window.field_variation (w : Window E) (Δ : ℝ)
    (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    w.field (realTimeVariation Δ f) =
      Δ • w.field (weight f 0) + ∑ j, w.field (shiftDerivative (flux f j) (unit j)) := by
  have ht : LocalTest f := ⟨f.smooth', hf⟩
  have hi := (w.integrable_sample (ht.weight 0) w.v).fun_smul Δ
  have hj (j : Fin 3) :=
    w.integrable_sample ((ht.flux j).shiftDerivative (unit j)) w.v
  have he (x : Point 2) : w.sample (realTimeVariation Δ f) w.v x =
      Δ • w.sample (weight f 0) w.v x +
        ∑ j, w.sample (shiftDerivative (flux f j) (unit j)) w.v x := by
    simp only [Window.sample, realTimeVariation_eq, add_smul, mul_smul, Finset.sum_smul]
  unfold Window.field Window.smear
  simp_rw [he]
  rw [integral_add hi (integrable_finsetSum _ (fun j _ => hj j)),
    integral_finsetSum _ (fun j _ => hj j), integral_smul]

/-- Distributional limits needed for one fixed test and one shrinking
window family. The last two limits concern only local covariance in
the window variables, before the special generator is used. -/
structure WindowLimits (u : ℝ → Window E) (Δ : ℝ) (f : RealTest) (a d b : E) : Prop where
  test : Tendsto (fun h => (u h).field f) (𝓝[>] 0) (𝓝 a)
  time : Tendsto (fun h => (u h).field (shiftDerivative f time)) (𝓝[>] 0) (𝓝 d)
  variation : Tendsto (fun h => (u h).field (realTimeVariation Δ f)) (𝓝[>] 0) (𝓝 b)
  dilation : Tendsto (fun h => (u h).smear (weight f 0) (u h).r.D -
    Δ • (u h).field (weight f 0)) (𝓝[>] 0) (𝓝 0)
  boost : ∀ j : Fin 2, Tendsto (fun h => (u h).smear (weight f j.succ) ((u h).r.B j))
    (𝓝[>] 0) (𝓝 0)

variable {u : ℝ → Window E} {a d b : E} {c : ℝ}

/-- Only the origin term still depends on the choice of radius. -/
theorem WindowLimits.special (h : WindowLimits u Δ f a d b)
    (hf : HasCompactSupport (f : Point 2 → ℝ))
    (ho : Tendsto (fun k => (u k).r.origin (c*k)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun k => (u k).specialField f (c*k)) (𝓝[>] 0) (𝓝 b) := by
  have ht := ((((Window.tendsto_smear_origin ho f).add h.dilation).add h.variation).add
      (h.boost 0)).add (h.boost 1)
  rw [zero_add, zero_add, add_zero, add_zero] at ht
  refine ht.congr fun k => ?_
  rw [Window.field_variation _ _ hf]
  rw [show Fin.succ (0 : Fin 2) = 1 from rfl, show Fin.succ (1 : Fin 2) = 2 from rfl]
  unfold Window.specialField
  abel

end UniqueCFT.Diamond
end
