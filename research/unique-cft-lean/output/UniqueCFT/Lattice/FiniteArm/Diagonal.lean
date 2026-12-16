module

public import UniqueCFT.Lattice.FiniteArm.Loss
public import UniqueCFT.Selection.Kernel.Budget
public import UniqueCFT.Selection.PotentialEnvelope
public import UniqueCFT.Entropy.FiniteArm.Net
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith

/-!
# A common envelope for fixed positive lengths

When the aperture shrinks, take a lattice secant at the square root
of the polygon error scale. Its weighted cost is bounded by the
retained slope up to a vanishing term. At each radius it eventually
dominates every fixed positive secant, by concavity. This argument
requires no bound on the full microscopic derivative.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open MeasureTheory Set Filter Real Loop Entropy.Sweep Entropy.FiniteArm
open QFTModel.Ising3D
open scoped Topology ENNReal

variable {ν : CriticalState} {t v : ℕ → ℝ} {α y : ℝ}

def SecantBound (ν : CriticalState) (t : ℕ → ℝ) (s b : ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → ∀ z : ℝ, (∀ᶠ j in atTop, z ≤ latticeSecant ν u (t j + s)) → z ≤ b

theorem latticeSecant.decreasing (ν : CriticalState) (t : ℝ) :
    AntitoneOn (fun u => latticeSecant ν u t) (Ioi 0) := by
  have h := planeStripEntropy ν
  exact scaled_antitone (exp_pos t)
    (secant_antitone (excess_concave h.submod h.translate h.nonneg (exp t))
      (excess_zero _ _).ge)

theorem secant_budget (ν : CriticalState) (t : ℕ → ℝ) (hα : 0 < α)
    (hp : ∀ j, 0 < v j) (hv : Tendsto v atTop (𝓝 0)) (hy : 0 ≤ y)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 y))
    (hb : ∀ᶠ j in atTop, armReading ν α (v j) (t j) ≤ a j) :
    ∃ g : ℝ → ℝ, Budget α y g ∧ ∀ᵐ s, SecantBound ν t s (g s) := by
  let f (j : ℕ) (s : ℝ) := ENNReal.ofReal (latticeSecant ν (v j) (t j+s))
  let G (s : ℝ) := liminf (fun j => f j s) atTop
  have hm (j) : Measurable (f j) :=
    ((latticeSecant.measurable ν (hp j).le).comp
      (measurable_const.add measurable_id)).ennreal_ofReal
  have hg : Measurable G := Measurable.liminf hm
  have hi : (∫⁻ s, G s ∂timeMeasure α) ≤ ENNReal.ofReal y := by
    refine (lintegral_liminf_le hm).trans ?_
    rw [← (ENNReal.tendsto_ofReal ha).liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [hb] with j hj
    have he := (timeMeasure.integrable_iff hα _).mpr (latticeSecant.weighted ν hα (hp j) (t j))
    have hn : 0 ≤ᵐ[timeMeasure α] (fun s => latticeSecant ν (v j) (t j+s)) :=
      Eventually.of_forall fun _ => (latticeSecant.bounds ν (hp j) _).1
    unfold f
    rw [← ofReal_integral_eq_lintegral_ofReal he hn,timeMeasure.smooth hα]
    exact ENNReal.ofReal_le_ofReal hj
  refine ⟨fun s => (G s).toReal, timeMeasure.budget hα hy hg
    ((timeMeasure.lintegral α G).ge.trans hi), (timeMeasure.ae_iff hα).mp ?_⟩
  filter_upwards [ae_lt_top hg (hi.trans_lt ENNReal.ofReal_lt_top).ne] with s hs
  intro u hu z hz
  apply (ENNReal.ofReal_le_iff_le_toReal hs.ne).mp
  refine le_liminf_of_le (h := ?_)
  filter_upwards [hz,hv.eventually_le_const hu] with j hj hju
  exact ENNReal.ofReal_le_ofReal (hj.trans
    (latticeSecant.decreasing ν _ (hp j) hu hju))

variable {P : AngularProfile} {k : ℕ → ℕ} {C δ K : ℝ}

/-- A single budget for all positive lengths, along the same mesh. -/
theorem PolygonLoss.diagonal (h : PolygonLoss ν P.α P.p C P.η δ K)
    (hr : Reserve P.p C P.η) (hd : 0 < δ) (hK : 0 ≤ K)
    (hk : Tendsto k atTop atTop)
    (hy : Tendsto (fun j => retainedReading ν P.α P.p C (P.scale (k j)) (t j)) atTop (𝓝 y)) :
    ∃ g : ℝ → ℝ, Budget P.α y g ∧ ∀ᵐ s, SecantBound ν t s (g s) := by
  let v (j : ℕ) := P.scale (k j) ^ (δ/2)
  have hv : Tendsto v atTop (𝓝 0) := (scale_power_tendsto_zero P (half_pos hd)).comp hk
  have hp (j : ℕ) : 0 < v j := rpow_pos_of_pos (P.admissible _).1 _
  have hn : 0 ≤ y := ge_of_tendsto' hy
    (fun j => (hr.retained (P.admissible _)).reading_nonneg ν P.kernel _)
  let D := 1 + 2 * (y+1)
  have ha := hy.add (hv.const_mul (K*D))
  rw [mul_zero,add_zero] at ha
  apply secant_budget ν t P.kernel hp hv hn ha
  filter_upwards [hy.eventually_le_const (lt_add_one y),hv.eventually_le_const zero_lt_one]
    with j hj hv'
  have he := P.admissible (k j)
  have hl := (hr.retained he).reading_le ν P.kernel (hp j) hv' (t j)
  refine hl.trans (add_le_add le_rfl ?_)
  have hb : 1 + baseReading ν P.α P.p (t j) ≤ D :=
    add_le_add_right ((hr.base_le ν P.kernel he _).trans
      (mul_le_mul_of_nonneg_left hj zero_le_two)) _
  have hu := (h _ he (t j)).trans (mul_le_mul_of_nonneg_left hb
    (mul_nonneg hK (rpow_nonneg he.1.le _)))
  have hsq : P.scale (k j) ^ δ = v j * v j := by
    rw [show δ = δ/2+δ/2 by ring,rpow_add he.1]
  rw [div_le_iff₀ (hp j)]
  rw [hsq] at hu
  exact hu.trans_eq (by ring)

end UniqueCFT.Selection.FiniteArm
end
