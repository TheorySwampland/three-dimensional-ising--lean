module

public import UniqueCFT.Entropy.Pressure.Continuity
public import UniqueCFT.Entropy.Pulse.Tests
public import UniqueCFT.Entropy.Pulse.Platform

/-!
# Fixed detectors under moving algebra limits

An ancillary copy of the detector identifies its entropy with that of
a fixed pair of algebras in a moving vector. The original matrix test
need only commute with the moved algebra eventually. This permits a
different starting index for every compact subset of a testing region.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open PulseWord.Algebra PulseWord.Algebra.Amplification Geometry.Wedge Filter
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U V : ℕ → Motion H} {n : ℕ}

theorem tendsto_copy {U : ℕ → Motion H} (hu : ∀ x, Tendsto (fun j => U j x) atTop (𝓝 x))
    (x : Aux n H) : Tendsto (fun j => copyMotion n (U j) x) atTop (𝓝 x) := by
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)
  have ht : Tendsto (fun j i => U j (x i)) atTop (𝓝 (e x)) :=
    tendsto_pi_nhds.mpr fun i => hu (x i)
  have h := (e.symm.continuous.tendsto _).comp ht
  rw [e.symm_apply_apply] at h
  exact h

theorem tendsto_move_symm (hu : ∀ x, Tendsto (fun j => U j x) atTop (𝓝 x))
    (x : Carrier n H) : Tendsto (fun j => (move n (U j)).symm x) atTop (𝓝 x) := by
  have ht : Tendsto (fun j => move n (U j) x) atTop (𝓝 x) :=
    tendsto_copy (U := fun j => copyMotion n (U j)) (tendsto_copy hu) x
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine (tendsto_iff_dist_tendsto_zero.mp ht).congr' (Eventually.of_forall fun j => ?_)
  change dist (move n (U j) x) x = dist ((move n (U j)).symm x) x
  rw [← (move n (U j)).isometry.dist_eq ((move n (U j)).symm x) x,
    LinearIsometryEquiv.apply_symm_apply, dist_comm]

variable [CompleteSpace H] {F P Q : VonNeumannAlgebra H} {Ω : H}

theorem tendsto_information_moving (hΩ : ‖Ω‖ = 1) (hf : Factor F) (hp : Apart P F)
    (hu : ∀ x, Tendsto (fun j => U j x) atTop (𝓝 x))
    (ha : ∀ᶠ j in atTop, Apart (conjugate (U j) P) F) :
    Tendsto (fun j => mutualInfo Ω F (conjugate (U j) P)) atTop (𝓝 (mutualInfo Ω F P)) := by
  obtain ⟨m,hm,⟨e⟩⟩ := hf
  let _ : NeZero m := ⟨hm⟩
  let z := joint e Ω
  let ψ (j : ℕ) := (move m (U j)).symm z
  have hz : ‖z‖ = 1 := norm_joint e hΩ
  have hψ (j : ℕ) : ‖ψ j‖ = 1 := (LinearIsometryEquiv.norm_map _ _).trans hz
  have hs := ancilla_factor m (show ‖put (0 : Fin m) Ω‖ = 1 from (put_norm _ _).trans hΩ)
  have ht := hs.mutual_tendsto hz (detector_apart m P) (tendsto_move_symm hu z) hψ
  rw [joint_information e hΩ hp] at ht
  apply ht.congr'
  filter_upwards [ha] with j hj
  have he := mutualInfo_conjugate (move m (U j)) (hψ j) (detector m H) (physical m P)
  have he' : move m (U j) (ψ j) = z := LinearIsometryEquiv.apply_symm_apply _ _
  rw [he', move, conjugate_ancilla, conjugate_lift, conjugate_lift] at he
  exact he.symm.trans (joint_information e hΩ hj)

variable {N : Net H} {S : Set Point} {X : ℕ → VonNeumannAlgebra H} {D : ℝ≥0∞}

theorem moving_bound (v : Vacuum Ω) (d : Pulse.CompactTests N S)
    (hpq : P ≤ Q) (ha : Apart Q (N.alg S))
    (hu : ∀ x, Tendsto (fun j => U j x) atTop (𝓝 x))
    (hv : ∀ x, Tendsto (fun j => V j x) atTop (𝓝 x))
    (hi : ∀ K : Set Point, IsCompact K → K ⊆ S → ∀ᶠ j in atTop, N.alg K ≤ X j)
    (he : ∀ᶠ j in atTop,
      Apart (conjugate (U j) P) (X j) ∧ Apart (conjugate (V j) Q) (X j) ∧
      chargeAt Ω (conjugate (U j) P) (conjugate (V j) Q) (X j) ≤ D) :
    chargeAt Ω P Q (N.alg S) ≤ D := by
  have ht := Transfers.tendsto (v.recovery.single d.matrices) d.matrices hpq ha
  apply le_of_tendsto ht
  refine Eventually.of_forall fun i => ?_
  obtain ⟨K,hk,hsub,hs⟩ := d.support i
  have hit := (hi K hk hsub).mono fun _ h => hs.trans h
  have hc := he.and hit
  have hf := d.matrices.factor i
  have h₁ := tendsto_information_moving v.unit hf (ha.mono hpq (d.matrices.subset i)) hu
    (hc.mono fun _ h => h.1.1.mono le_rfl h.2)
  have h₂ := tendsto_information_moving v.unit hf (ha.mono le_rfl (d.matrices.subset i)) hv
    (hc.mono fun _ h => h.1.2.1.mono le_rfl h.2)
  apply le_of_tendsto (ENNReal.tendsto_ofReal (h₂.sub h₁))
  exact hc.mono fun _ h => (change_le hf h.2 _ _ _).trans h.1.2.2

end UniqueCFT.Entropy.Pressure
end
