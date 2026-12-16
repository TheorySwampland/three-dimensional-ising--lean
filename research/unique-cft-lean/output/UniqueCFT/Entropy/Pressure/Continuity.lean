module

public import UniqueCFT.Entropy.Pressure.Motion
import Mathlib.Topology.Sequences

/-! Continuity of the finite detector reading along a nonnegative
translation ray. Only the finite-side continuity theorem at a fixed
pair of algebras is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open PulseWord.Algebra PulseWord.Algebra.Amplification Geometry.Wedge Filter Set
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F P : VonNeumannAlgebra H} {Ω : H} {U : Flow (Motion H)}

theorem continuous_information {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] (hf : Factor F) (hp : Apart F P)
    {v : α → H} (hc : Continuous v) (hu : ∀ t, ‖v t‖ = 1) :
    Continuous (fun t => mutualInfo (v t) F P) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro u h
  exact hf.mutual_tendsto (hu t) hp ((hc.tendsto t).comp h) (fun _ => hu _)

/-- A fixed amplification works for all nonnegative parameters. -/
theorem continuousOn_information (hΩ : ‖Ω‖ = 1) (hf : Factor F) (hp : Apart P F)
    (hh : ∀ t : ℝ, 0 ≤ t → conjugate (U t) P ≤ P)
    (hc : ∀ x, Continuous (fun t => U t x)) :
    ContinuousOn (fun t => mutualInfo Ω F (conjugate (U t) P)) (Ici 0) := by
  obtain ⟨n, hn, ⟨e⟩⟩ := hf
  let _ : NeZero n := ⟨hn⟩
  let v (t : ℝ) := liftFlow n U (-t) (joint e Ω)
  have hv : Continuous v := (continuous_liftFlow hc _).comp continuous_neg
  have hu (t : ℝ) : ‖v t‖ = 1 := (LinearIsometryEquiv.norm_map _ _).trans (norm_joint e hΩ)
  have hs := ancilla_factor n (show ‖put (0 : Fin n) Ω‖ = 1 from (put_norm _ _).trans hΩ)
  refine (continuous_information hs (detector_apart n P) hv hu).continuousOn.congr ?_
  intro t ht
  have hg := hp.mono (hh t ht) le_rfl
  have he := mutualInfo_conjugate (liftFlow n U t) (hu t) (detector n H) (physical n P)
  have hx : liftFlow n U t (v t) = joint e Ω := by
    unfold v
    rw [Flow.neg]
    exact (liftFlow n U t).apply_symm_apply _
  rw [hx] at he
  change mutualInfo (joint e Ω)
    (conjugate (copyMotion n (copyMotion n (U t))) (ancilla (Fin n) (Aux n H)))
    (conjugate (copyMotion n (copyMotion n (U t))) (lift (Fin n) (lift (Fin n) P))) = _ at he
  rw [conjugate_ancilla, conjugate_lift, conjugate_lift] at he
  exact (joint_information e hΩ hg).symm.trans he

end UniqueCFT.Entropy.Pressure
end
