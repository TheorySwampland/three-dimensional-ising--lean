module

public import UniqueCFT.Conformal.Probe.Patch
public import UniqueCFT.Conformal.Probe.Cover
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Vanishing of the two-label collision tail. Counting centers costs
three powers and integrating the two labels supplies six minus four
times the upper spin exponent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory MeasureTheory.Measure Metric Set Filter Observation.Collision

variable {X B Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  [MeasurableSpace B] [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  {ρ : Measure B} [IsProbabilityMeasure ρ] {μ : Measure X} [IsFiniteMeasure μ]
  {p : B → Ω → ℝ} {ξ : Ω → X → ℝ} {γ l r c K R : ℝ}
  {n : ℕ} {i j : Fin n}

private theorem volume_ball (ν : Measure X) [IsAddHaarMeasure ν]
    (hdim : Module.finrank ℝ X = 3) (hr : 0 < r) :
    ν.real (ball 0 r) = r ^ 3 * ν.real (ball 0 1) := by
  rw [Measure.real, Measure.real, addHaar_ball_of_pos ν 0 hr, hdim,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ r ^ 3)]

private theorem cancel_volume {A D m : ℝ} (hr : 0 < r) (hm : 0 < m)
    (h : r ^ 3 * m * A ≤ (R+1) ^ 3 * m * (D * r ^ (6 - 4 * γ))) :
    A ≤ (R+1) ^ 3 * D * r ^ (3 - 4 * γ) := by
  apply le_of_mul_le_mul_left _ (show 0 < r ^ 3 * m by positivity)
  refine h.trans_eq ?_
  have he : r ^ (6 - 4 * γ) = r ^ 3 * r ^ (3 - 4 * γ) := by
    rw [show 6 - 4 * γ = 3 + (3 - 4 * γ) by ring, Real.rpow_add hr]
    norm_num
  rw [he]
  ring

/-- A single close pair. The reference volume ν is used only for
averaging the centers and cancels out of the bound. -/
theorem close_pair (ν : Measure X) [IsAddHaarMeasure ν]
    (hdim : Module.finrank ℝ X = 3)
    (mp : ∀ s, Measurable fun b => p b s)
    (hp : ∀ b s, 0 ≤ p b s) (hp1 : ∀ b, ∑ s, p b s = 1) (mξ : ∀ s, Measurable (ξ s))
    (hc : 0 < c) (hK : 1 ≤ K) (hl : l ≤ 1) (hγ : γ < 3 / 4)
    (hfull : Window ρ p ξ γ c K μ l)
    (hr : 0 < r) (hr' : r ≤ 1) (hR : 0 ≤ R) (hs : ∀ᵐ x ∂μ, ‖x‖ ≤ R)
    (hball : ∀ x : X, Window ρ p ξ γ c K (μ.restrict (ball x (2*r))) r)
    (hij : i ≠ j) :
    (∫ z in univ ×ˢ {x : Fin n → X | dist (x i) (x j) < r}, kernel p ξ n z.1 z.2 ^ 2
      ∂ρ.prod (locations μ n)) ≤ (R+1) ^ 3 *
      (labelConstant K c ^ n * Real.sqrt (n.factorial : ℝ)) ^ 2 * r ^ (3 - 4 * γ) := by
  let a (k : Fin n) (z : B × (Fin n → X)) := z.2 k
  have ma (k) : Measurable (a k) := (measurable_pi_apply k).comp measurable_snd
  have ha : ∀ᵐ z ∂ρ.prod (locations μ n), ‖a i z‖ ≤ R :=
    quasiMeasurePreserving_snd.ae (p := fun x : Fin n → X => ‖x i‖ ≤ R)
      ((Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => μ) (i := i)).eventually hs)
  have hi := (kernel_memLp mp hp hp1 mξ hfull n).integrable_sq
  have hv : 0 < ν.real (ball 0 1) := ENNReal.toReal_pos
    (measure_ball_pos ν 0 zero_lt_one).ne' measure_ball_lt_top.ne
  apply cancel_volume hr hv
  rw [← volume_ball ν hdim (show 0 < R + 1 by linarith)]
  have he : (univ : Set B) ×ˢ {x : Fin n → X | dist (x i) (x j) < r} =
      {z | dist (a i z) (a j z) < r} := by ext; simp [a]
  rw [he]
  apply close_pair_cover ν hdim hr hr' (ma i) (ma j) ha hi (fun _ => sq_nonneg _)
  intro x
  have hset : {z | a i z ∈ ball x (2*r) ∧ a j z ∈ ball x (2*r)} =
      (univ : Set B) ×ˢ pairPatch i j (ball x (2*r)) := by ext; simp [a, pairPatch]
  rw [hset]
  exact pairPatch_bound mp hp hp1 mξ hc hK hl hγ hfull (hball x) hij

end UniqueCFT.Probe
end
