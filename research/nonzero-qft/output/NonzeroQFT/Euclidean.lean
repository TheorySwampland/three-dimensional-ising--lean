module

public import NonzeroQFT.EuclideanLattice
public import NonzeroQFT.EuclideanRotation

/-! Recover translations and improper orthogonal motions from the microscopic model. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom Filter
open scoped Topology

/-- A continuous translation is approximated by exact lattice translations; the
uniform weighted correlation estimate controls the changing Schwartz test. -/
theorem vanishingTranslationDefect (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a) :
    VanishingTranslationDefect ν p a := by
  intro n v f g hfg
  by_cases hn : n = 0
  · subst n
    have hgf : g = f := SchwartzMap.ext fun x =>
      (hfg x).trans (congrArg f (Subsingleton.elim _ _))
    simp [hgf]
  · let vj (j : ℕ) := latticePoint (a j) (translationSite (a j) v)
    let fj (j : ℕ) := translateTest (vj j) f
    have hg : translateTest v f = g := SchwartzMap.ext fun x =>
      (translateTest_apply v f x).trans (hfg x).symm
    have hf : Tendsto fj atTop (𝓝 g) := hg ▸
      ((continuous_translateTest f).tendsto v).comp (tendsto_latticePoint_translationSite ha v)
    have hdiff : Tendsto (fun j => g - fj j) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := g)).sub hf
    have heq (j : ℕ) := cutoffJointMoment_lattice_translate ν p (ha.1 j)
      (translationSite (a j) v) f (fj j) (translateTest_apply (vj j) f)
    refine (hw.tendsto_zero_of_test ha.1 (Nat.pos_of_ne_zero hn) hdiff).congr fun j => ?_
    change cutoffJointMomentLinear ν p (ha.1 j) n (g - fj j) = _
    rw [map_sub]
    exact congrArg (fun c => cutoffJointMoment ν p (a j) n g - c) (heq j)

/-- The critical state needs only a proper rotation input for full Euclidean covariance. -/
theorem euclideanDefect_of_rotation (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (hr : VanishingRotationDefect ν p a) : VanishingEuclideanDefect ν p a := by
  refine hr.euclidean (vanishingTranslationDefect ν p ha hw) ?_
  intro n f g hfg
  simpa only [fun j => cutoffJointMoment_neg ν p (ha.1 j) f g hfg, sub_self] using
    (tendsto_const_nhds (x := (0 : ℂ)) (f := atTop (α := ℕ)))

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
