module

public import UniqueCFT.Lattice.Inner.Saturation.Shift
import Mathlib.Tactic.Linarith

/-! The equality transfer with the actual retained angular mask. A
bounded logarithmic shift may be chosen before invoking the operator
comparison. All absolute errors then return to the original center. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ContactTransfer.WindowTrials

open MeasureTheory Filter Set Real TopologicalSpace Selection Selection.FiniteArm
open Entropy Entropy.Sweep Entropy.Sweep.Inner Entropy.Sweep.Inner.Saturation
open QFTModel.Ising3D (CriticalState)
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {ν : CriticalState}
    {t ε ξ : ℕ → ℝ} {α p C η δ K A : ℝ}

theorem restore_readings (h : WindowTrials Ω M (fun j => exp (t j)))
    (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hr : PlanarRigid Ω M)
    (hc : ∀ r : ℝ, 0 < r → CircleCover M r)
    (hscale : ∀ r : ℝ, 0 < r → PlanarMap Ω M M (fun z => r • z))
    (ht : Tendsto t atTop atTop) (hα : 0 < α) (hp : Reserve p C η)
    (hε : ∀ j, ε j ∈ Ioc 0 η) (he : Tendsto ε atTop (𝓝 0))
    (hl : PolygonLoss ν α p C η δ K) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hy : Tendsto (fun j => retainedReading ν α p C (ε j) (t j))
      atTop (𝓝 (armSlope (netContact Ω M 1)))) :
    Saturated (timeMeasure α)
        (fun j s => maskedArms ν (retainedWeight p C (ε j)) (t j+s)) (netContact Ω M 1) ∧
      Restored ν α t (netContact Ω M 1) := by
  have hw (j) : Mask (angleMask (retainedWeight p C (ε j))) (ε j) := (hp.retained (hε j)).valid
  have hs := h.masked_saturated ν hΩ hm hr hc ht hw (fun j => (hε j).1.le) he hα hscale hy
  exact ⟨hs,hs.restore_of_polygon hp hα hε he hl hδ hK
    (hy.eventually_le_const (lt_add_one _))⟩

theorem restore_shifted (h : WindowTrials Ω M (fun j => exp (t j + ξ j)))
    (hΩ : ‖Ω‖ = 1) (hm : PlanarLocal M) (hr : PlanarRigid Ω M)
    (hc : ∀ r : ℝ, 0 < r → CircleCover M r)
    (hscale : ∀ r : ℝ, 0 < r → PlanarMap Ω M M (fun z => r • z))
    (ht : Tendsto t atTop atTop) (hξ : ∀ᶠ j in atTop, |ξ j| ≤ A)
    (hα : 0 < α) (hp : Reserve p C η)
    (hε : ∀ j, ε j ∈ Ioc 0 η) (he : Tendsto ε atTop (𝓝 0))
    (hl : PolygonLoss ν α p C η δ K) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hy : Tendsto (fun j => retainedReading ν α p C (ε j) (t j + ξ j))
      atTop (𝓝 (armSlope (netContact Ω M 1)))) :
    Saturated (timeMeasure α)
        (fun j s => maskedArms ν (retainedWeight p C (ε j)) (t j+s)) (netContact Ω M 1) ∧
      Restored ν α t (netContact Ω M 1) := by
  have hu : ∀ᶠ j in atTop, |(-ξ j)| ≤ A := hξ.mono fun _ hj => (abs_neg _).trans_le hj
  have ht' : Tendsto (fun j => t j + ξ j) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [ht.eventually (eventually_ge_atTop (b + A)),hξ] with j hj hj'
    linarith only [hj,(abs_le.mp hj').1]
  have hw (j) : Mask (angleMask (retainedWeight p C (ε j))) (ε j) := (hp.retained (hε j)).valid
  obtain ⟨hs,hf⟩ := h.restore_readings hΩ hm hr hc hscale ht' hα hp hε he hl hδ hK hy
  have hs' := hs.shift hα hw (u := fun j => -ξ j) hu
  have hf' := hf.shift hα (u := fun j => -ξ j) hu
  simpa only [add_neg_cancel_right] using And.intro hs' hf'

end UniqueCFT.ContactTransfer.WindowTrials
end
