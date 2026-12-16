module

public import UniqueCFT.Lattice.Inner.Saturation.Loss

/-! Recovery of the two full lattice readings from saturation and the
unit loss. The large-scale hypothesis is imposed only at the retained
slope. No conclusion about convergence of the whole initial slope is
asserted. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Saturation

open MeasureTheory Set Filter Real Selection Selection.Loop Selection.FiniteArm
open QFTModel.Ising3D (CriticalState)
open scoped Topology

variable {ν : CriticalState} {α p C η δ K : ℝ} {q : ℝ → ℝ → ℝ} {ε t : ℕ → ℝ}

/-- Unmasked half-arm and finite contact convergence in relative units. -/
structure Restored (ν : CriticalState) (α : ℝ) (t : ℕ → ℝ) (q : ℝ → ℝ → ℝ) : Prop where
  excess : ∀ a, 0 < a →
    Tendsto (fun j => ∫ s, |Sweep.excess (planeEntropy ν) (exp (t j+s)) (a*exp (t j+s)) -
      armLimit q a| ∂timeMeasure α) atTop (𝓝 0)
  contact : ∀ a b, 0 < a → 0 < b →
    Tendsto (fun j => ∫ s, |Sweep.contact (planeEntropy ν) (exp (t j+s))
      (b*exp (t j+s)) (a*exp (t j+s)) - q a b| ∂timeMeasure α) atTop (𝓝 0)

/-- A retained scalar profile plus a vanishing multiple of the common
unit loss gives the full profile at the same fixed length. -/
private theorem lift_error {F G U : ℕ → ℝ → ℝ} {A y : ℝ}
    (hα : 0 < α) (hi : ∀ j, Integrable (G j) (timeMeasure α))
    (hu : ∀ j, Integrable (U j) (timeMeasure α))
    (hle : ∀ j s, |F j s - G j s| ≤ A * U j s)
    (hg : Tendsto (fun j => ∫ s, |G j s - y| ∂timeMeasure α) atTop (𝓝 0))
    (ht : Tendsto (fun j => ∫ s, U j s ∂timeMeasure α) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ s, |F j s - y| ∂timeMeasure α) atTop (𝓝 0) := by
  let := timeMeasure.probability hα
  have hz := (ht.const_mul A).add hg
  rw [mul_zero,zero_add] at hz
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_ hz
  intro j
  have hgi : Integrable (fun s => |G j s - y|) (timeMeasure α) :=
    ((hi j).sub (integrable_const y)).abs
  rw [← integral_const_mul,← integral_add ((hu j).const_mul A) hgi]
  refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (((hu j).const_mul A).add hgi) (.of_forall fun s => ?_)
  exact (abs_sub_le (F j s) (G j s) y).trans (add_le_add (hle j s) le_rfl)

def retainedWeight (p C e : ℝ) := retainedCut p e (reserve p C e)

theorem Saturated.restore
    (h : Saturated (timeMeasure α)
      (fun j s => maskedArms ν (retainedWeight p C (ε j)) (t j+s)) q)
    (hr : Reserve p C η) (hα : 0 < α) (hε : ∀ j, ε j ∈ Ioc 0 η)
    (hl : Tendsto (fun j => smooth α (unitLoss ν (retainedMask p C (ε j))) (t j))
      atTop (𝓝 0)) : Restored ν α t q := by
  let u (j : ℕ) (s : ℝ) := unitLoss ν (retainedMask p C (ε j)) (t j+s)
  have hu (j) : Integrable (u j) (timeMeasure α) :=
    (timeMeasure.integrable_iff hα _).mpr ((hr.retained (hε j)).loss_weighted ν hα _)
  have ht : Tendsto (fun j => ∫ s, u j s ∂timeMeasure α) atTop (𝓝 0) :=
    hl.congr fun j => (timeMeasure.smooth hα _ _).symm
  have hw (j) : Mask (angleMask (retainedWeight p C (ε j))) (ε j) := (hr.retained (hε j)).valid
  have hi (j) := maskedSlope_integrable ν (hw j) hα (t j)
  have ha (j) := maskedArms_family ν (hw j) (t j)
  constructor
  · intro a hp
    exact lift_error hα (fun j => (ha j).integrable_limit (hi j) hp) hu
      (fun j s => (hr.retained (hε j)).excess_loss ν hp (t j+s)) (h.excess a hp) ht
  · intro a b hp hb
    exact lift_error hα (fun j => (ha j).integrable_contact (hi j) hp hb) hu
      (fun j s => (hr.retained (hε j)).contact_loss ν hp hb (t j+s)) (h.contact a b hp hb) ht

theorem Saturated.restore_of_polygon
    (h : Saturated (timeMeasure α)
      (fun j s => maskedArms ν (retainedWeight p C (ε j)) (t j+s)) q)
    (hr : Reserve p C η) (hα : 0 < α) (hε : ∀ j, ε j ∈ Ioc 0 η)
    (he : Tendsto ε atTop (𝓝 0)) (hp : PolygonLoss ν α p C η δ K)
    (hδ : 0 < δ) (hK : 0 ≤ K) {y : ℝ}
    (hb : ∀ᶠ j in atTop, retainedReading ν α p C (ε j) (t j) ≤ y) :
    Restored ν α t q :=
  h.restore hr hα hε (hp.vanish hδ hK hr hα hε he hb)

end UniqueCFT.Entropy.Sweep.Inner.Saturation
end
