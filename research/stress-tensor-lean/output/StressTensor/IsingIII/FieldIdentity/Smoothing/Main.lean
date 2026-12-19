module

public import StressTensor.IsingIII.FieldIdentity.Smoothing.Closure
import Mathlib.Tactic.Positivity

/-! # Local time translates give a simultaneous graph core -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.FieldIdentity

open Filter MeasureTheory UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain
open StressTensor.IsingIII.RealTime
open scoped InnerProductSpace Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E}

/-- It suffices for the target subspace to contain the short time orbits
of a dense set of smooth vectors. The dense set need not be linear and
the generator need not be bounded below. -/
theorem graphCore_of_local_orbits {P : Submodule ℂ E} {D : Set E}
    (hd : Dense D) (hs : ∀ y ∈ D, SmoothVector U y)
    (hl : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ y ∈ D, U.U t y ∈ P) :
    RealTime.Band.GraphCore U (P : Set E) := by
  intro x hx
  have happrox (n : ℕ) : ∃ v : ↥(P ⊓ Schur.smoothDomain U),
      ‖Smoothing.coordinates U P n v - (fun i : Fin n => (Band.shift U)^[i.val] x)‖ <
        1 / ((n : ℝ) + 1) := by
    have hc : (fun i : Fin n => (Band.shift U)^[i.val] x) ∈
        closure ((Smoothing.coordinates U P n).range : Set (Fin n → E)) :=
      Smoothing.coordinates_mem hd hs hl hx n
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ :=
      Metric.mem_closure_iff.mp hc (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨v, by rwa [dist_comm, dist_eq_norm] at hv⟩
  choose v hv using happrox
  refine ⟨fun n => (v n).val, fun n => ⟨(v n).property.1, (v n).property.2⟩, fun k => ?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop k] with n hn
  exact (norm_le_pi_norm (Smoothing.coordinates U P n (v n) -
    (fun i : Fin n => (Band.shift U)^[i.val] x)) ⟨k, hn⟩).trans (hv n).le

/-- Local-time criterion in the positive-spectrum setting with smooth
initial and target submodules. -/
theorem graphCore_of_local_time (hU : PositiveSpectrum U) {P D : Submodule ℂ E}
    (hd : Dense (D : Set E)) (hs : ∀ x ∈ D, SmoothVector U x)
    (hp : ∀ x ∈ P, SmoothVector U x)
    (hl : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ x ∈ D, U.U t x ∈ P) :
    RealTime.Band.GraphCore U (P : Set E) := by
  -- The stronger orbit criterion drops these two hypotheses.
  have _ := hU
  have _ := hp
  exact graphCore_of_local_orbits hd hs hl

end StressTensor.IsingIII.FieldIdentity
