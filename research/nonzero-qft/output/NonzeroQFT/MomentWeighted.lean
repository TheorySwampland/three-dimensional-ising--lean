module

public import NonzeroQFT.MomentCutoff
public import NonzeroQFT.OSGrowth
import NonzeroQFT.OSCutoffProduct
import NonzeroQFT.OSTensorPower

/-! Uniform probe moment bounds from weighted lattice correlation growth. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom Filter MeasureTheory

/-- Weighted correlation growth controls each even moment on a tail of the mesh sequence.
Finite-cutoff integrability and the even-moment estimates then control all mixed products. -/
theorem WeightedCorrelationGrowth.uniformProbeMomentBounds
    {ν : ProbabilityMeasure SpinConfiguration} {p : NormalizationProbe} {a : ℕ → ℝ}
    (h : WeightedCorrelationGrowth ν p a) (hpos : ∀ j, 0 < a j) :
    HasUniformProbeMomentBounds ν p a := by
  apply HasUniformProbeMarginalBounds.mixed _ hpos
  intro k f
  cases k with
  | zero => exact ⟨1, Eventually.of_forall fun _ => by simp⟩
  | succ k =>
    obtain ⟨s, D, _, _, hgrowth⟩ := h
    let n := 2 * (k + 1)
    have hn : 0 < n := Nat.mul_pos (by decide) (Nat.succ_pos k)
    obtain ⟨t, ht⟩ := exists_realTensor n (fun _ => f)
    refine ⟨D ^ n * Real.sqrt (n.factorial : ℝ) * growthSeminorm (n * s) t, ?_⟩
    filter_upwards [hgrowth n hn] with j hj
    have hbound := norm_cutoffJointMoment_le_weighted ν p (a j) s t
      (summable_norm_joint_latticePoint (hpos j) n t) _ hj
    rw [cutoffJointMoment_eq_mixedMoment ν p (isMagnetizationAtMesh (hpos j)) (fun _ => f) t ht,
      Complex.norm_real, Real.norm_eq_abs] at hbound
    simpa only [mixedMoment, Fin.prod_const] using (le_abs_self _).trans hbound

end ConstructiveQFT.Model.Ising3D.ScalingLimit
