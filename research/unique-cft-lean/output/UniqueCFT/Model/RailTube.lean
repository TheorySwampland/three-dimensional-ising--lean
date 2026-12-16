module

public import UniqueCFT.Model.RailSchedule
public import UniqueCFT.Model.Shared
public import UniqueCFT.Conformal.Pressure.NotchPhysical

/-!
# Common good radii for the physical pulse words

These geometric identities depend only on the chosen limit, its
reconstruction and qualitative isolated-window finiteness. No
smoothing or convergence of the contact trajectory is required.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Filter MeasureTheory Set Entropy Entropy.Pulse Entropy.Planar Entropy.PulseWord
open Geometry.Wedge Geometry.Pulse Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {mesh : ℕ → ℝ} {R : WightmanFamily 2} {r δ τ k : ℝ}
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hR : IsWightmanReconstruction μ R)
    (hc : IsolatedCost (vacuum R) (planeNet (completedGround hμ hR).net))

theorem completed_gluing (s : Speed r δ τ k)
    (u : Frames (completedGround hμ hR).net (vacuum R) δ τ k) :
    Gluing (completedGround hμ hR).net r δ τ k :=
  s.gluing (physical_propagation hμ hR) (completed_cover hμ hR r) u

include hc

theorem completed_disk_seams :
    let N := (completedGround hμ hR).net
    ∀ᵐ r : ℝ, ∀ w τ k, Speed r w τ k → RailMotion N (vacuum R) r →
      ∀ u : Frames N (vacuum R) w τ k, DiskSeam u r := by
  let D := canonical (ν := ν) hμ
  exact D.disk_seam_of_plane (ν := ν) hμ (Wick.orientedPlane hμ hR)
    (represented_disk hμ hR D) (completed_cuts hμ hR hc) (completedGround hμ hR).cyclic
    (completed_reflection hμ hR)

theorem completed_tube_duality (d : RailSchedule (completedGround hμ hR).net (vacuum R) r)
    (s : Speed r δ τ k) (V : RailMotion (completedGround hμ hR).net (vacuum R) r)
    (hf : ∀ w : PulseWord.Path, GoodTube (planeNet (completedGround hμ hR).net) r
      (duration δ w)) : TubeDuality (completedGround hμ hR).net s := by
  let D := canonical (ν := ν) hμ
  intro w hw
  exact D.tube_duality (ν := ν) hμ (Wick.orientedPlane hμ hR)
    (Wick.orientedPlane_vacuum hμ hR) (represented_disk hμ hR D)
    (completed_cuts hμ hR hc) hc d (vacuum_information R)
    (PulseWord.Algebra.spatialRepresents (vacuum_information R).unit) s V hf hw

theorem completed_step_duality :
    let N := (completedGround hμ hR).net
    ∀ᵐ r : ℝ, ∀ (j : ℕ) (τ k : ℝ), ∀ s : Speed r (SharedRows.step j) τ k,
      RailSchedule N (vacuum R) r → RailMotion N (vacuum R) r → TubeDuality N s := by
  let D := canonical (ν := ν) hμ
  let M := planeNet (completedGround hμ hR).net
  have ho : Notch.Outer M := by
    unfold M
    rw [D.represent_planeNet_eq (ν := ν) hμ (Wick.orientedPlane hμ hR)
      (represented_disk hμ hR D)]
    exact D.notch_outer (ν := ν) hμ (Wick.orientedPlane hμ hR)
  have hh (i : ℕ) := countable_bad_mesh ho (completed_local hμ hR).isotone
    (fun _ => SharedRows.step i) monotoneOn_const
  have he : ∀ᵐ r : ℝ, ∀ i, ¬ (0 < r ∧ 0 ≤ SharedRows.step i ∧ ∃ w : PulseWord.Path,
      ¬ GoodTube M r (duration (SharedRows.step i) w)) := by
    apply ae_all_iff.mpr
    intro i
    simpa only [ae_iff,not_not,mem_ofPred_eq] using (hh i).measure_zero (volume : Measure ℝ)
  filter_upwards [he] with r hr
  intro i τ k s d V
  exact completed_tube_duality hμ hR hc d s V (fun w => of_not_not fun hn =>
    hr i ⟨s.radius,s.step.le,w,hn⟩)

end UniqueCFT.GNS
end
