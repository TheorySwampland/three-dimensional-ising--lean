module

public import StressTensor.IsingIII.PlanePair.Basic
import Mathlib.Tactic.Ring

/-! # Spatial translation of the sharp plane windows -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.PlanePair

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic
open UniqueCFT.Entropy.Planar
open scoped Topology

attribute [local instance] Wick.plane_le

/-- The spatial support of a test translated by `y` shifts by the same
vector under the complex coordinate on the magnetic plane. -/
theorem region_moveTrial (y : Plane.Place) (u : Plane.trials) :
    Plane.region (Plane.moveTrial y u) ⊆ (fun w : ℂ => w + Plane.planar y) '' Plane.region u := by
  rintro _ ⟨x, hx, rfl⟩
  have hs : x - y ∈ tsupport u.val := by
    change x ∈ tsupport (u.val ∘ ⇑(Homeomorph.subRight y)) at hx
    rw [tsupport_comp_eq_preimage] at hx
    exact hx
  refine ⟨_, ⟨_, hs, rfl⟩, ?_⟩
  simp only [Plane.planar, Pi.sub_apply, Complex.ofReal_sub]
  ring

variable {ν : CriticalState} {μ : FieldLaw} {p : NormalizationTest} {a : ℕ → ℝ}
    (hμ : IsSubsequentialScalingLimit ν p a μ)

/-- Pass the spatial translation of each regularizing layer through
the strong limit giving the sharp reading. -/
theorem shift_trial (y : Plane.Place) (u : Plane.trials) :
    ((Wick.traceProfile hμ).onTrials (Plane.moveTrial y u)).val =
      Coupling.shiftLp hμ (Plane.join 0 y) ((Wick.traceProfile hμ).onTrials u).val := by
  refine tendsto_nhds_unique_of_eventuallyEq ((Wick.traceProfile hμ).converges _)
    (((Coupling.shiftLp hμ (Plane.join 0 y)).continuous.tendsto _).comp
      ((Wick.traceProfile hμ).converges u)) ?_
  exact Eventually.of_forall fun _ => by
    simp only [Function.comp_apply, Plane.Profile.test_move, Plane.shiftLp_vector]

theorem shift_trial_ae (y : Plane.Place) (u : Plane.trials) :
    ((Wick.traceProfile hμ).onTrials (Plane.moveTrial y u)).val =ᵐ[μ.toMeasure]
      fun ω => ((Wick.traceProfile hμ).onTrials u).val (Coupling.shift (Plane.join 0 y) ω) := by
  rw [shift_trial]
  exact Lp.coeFn_compMeasurePreserving _ (Coupling.shift_preserving hμ _)

end StressTensor.IsingIII.PlanePair
