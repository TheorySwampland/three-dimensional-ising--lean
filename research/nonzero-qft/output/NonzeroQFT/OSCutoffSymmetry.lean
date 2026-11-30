module

public import NonzeroQFT.OSCutoff
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! Permutation and conjugation identities for the lattice moment formula. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom Filter MeasureTheory
open scoped BigOperators Topology

/-- Relabelling the sites in the joint lattice sum permutes the test arguments. -/
theorem cutoffJointMoment_permutation (ν : ProbabilityMeasure SpinConfiguration)
    (p : NormalizationProbe) (a : ℝ) (n : ℕ) (τ : Equiv.Perm (Fin n)) (f g : Test 2 n)
    (hfg : ∀ x, g x = f (fun i => x (τ i))) :
    cutoffJointMoment ν p a n f = cutoffJointMoment ν p a n g := by
  unfold cutoffJointMoment
  congr 1
  funext σ
  let e := (Equiv.piCongrLeft (fun _ : Fin n => Site) τ).symm
  rw [← e.tsum_eq]
  refine tsum_congr fun z => ?_
  rw [hfg]
  have hw := Equiv.prod_comp τ (fun i => (normalization ν p a)⁻¹ *
    (a ^ 3 * spinValue σ (z i)))
  simp only [e, Equiv.piCongrLeft_symm_apply, hw]

/-- The lattice coefficients are real, so conjugating the test conjugates the moment. -/
theorem cutoffJointMoment_conj (ν : ProbabilityMeasure SpinConfiguration)
    (p : NormalizationProbe) (a : ℝ) (n : ℕ) (f g : Test 2 n)
    (hfg : ∀ x, g x = starRingEnd ℂ (f x)) :
    starRingEnd ℂ (cutoffJointMoment ν p a n f) = cutoffJointMoment ν p a n g := by
  unfold cutoffJointMoment
  change Complex.conjCLE _ = _
  rw [← Complex.conjCLE.integral_comp_comm]
  congr 1
  funext σ
  rw [Complex.conjCLE.map_tsum]
  refine tsum_congr fun z => ?_
  rw [hfg]
  change starRingEnd ℂ (_ * _) = _
  rw [map_mul, Complex.conj_ofReal]

/-- The pointwise scaling limit inherits permutation symmetry from the joint lattice sums. -/
theorem cutoffJointMoment_limit_permutation {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} {M : MomentDistribution}
    (hconv : ∀ n (f : Test 2 n),
      Tendsto (fun j => cutoffJointMoment ν p (a j) n f) atTop (𝓝 (M n f)))
    (n : ℕ) (τ : Equiv.Perm (Fin n)) (f g : Test 2 n)
    (hfg : ∀ x, g x = f (fun i => x (τ i))) : M n f = M n g := by
  apply tendsto_nhds_unique (hconv n f)
  exact (hconv n g).congr fun j => (cutoffJointMoment_permutation ν p (a j) n τ f g hfg).symm

/-- The pointwise scaling limit inherits complex conjugation from the joint lattice sums. -/
theorem cutoffJointMoment_limit_conj {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} {M : MomentDistribution}
    (hconv : ∀ n (f : Test 2 n),
      Tendsto (fun j => cutoffJointMoment ν p (a j) n f) atTop (𝓝 (M n f)))
    (n : ℕ) (f g : Test 2 n) (hfg : ∀ x, g x = starRingEnd ℂ (f x)) :
    starRingEnd ℂ (M n f) = M n g := by
  have hconj := (Complex.conjCLE.continuous.tendsto (M n f)).comp (hconv n f)
  apply tendsto_nhds_unique hconj
  exact (hconv n g).congr fun j => (cutoffJointMoment_conj ν p (a j) n f g hfg).symm

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
