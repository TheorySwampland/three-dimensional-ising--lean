module

public import NonzeroQFT.HankelPacket
public import NonzeroQFT.OSSymmetry

import NonzeroQFT.EuclideanTranslationTest
import NonzeroQFT.OS
import NonzeroQFT.OSWeightedLimit

/-! Continuity of a reflected polynomial pairing as its right probes are translated. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory OsterwalderSchraderAxiom

private theorem continuous_mixedMoment_append_shift {μ : FieldLaw} {M : MomentDistribution}
    (hM : RepresentsFieldMoments μ M) {r s : ℕ}
    (g : Fin r → RealTest) (f : Fin s → RealTest) (v : Point 2) :
    Continuous (fun t : ℝ =>
      (mixedMoment μ (Fin.append g (fun j => shiftProbe (t • v) (f j))) : ℂ)) := by
  obtain ⟨_, T, hT, _⟩ := hM (r + s) (Fin.append g f)
  let u (t : ℝ) : Config 2 (r + s) := Fin.append (fun _ : Fin r => 0) (fun _ : Fin s => t • v)
  have hu : Continuous u := by
    apply continuous_pi
    intro l
    refine Fin.addCases (fun i => ?_) (fun j => ?_) l
    · simpa only [u, Fin.append_left] using
        (continuous_const : Continuous (fun _ : ℝ => (0 : Point 2)))
    · simp only [u, Fin.append_right]
      fun_prop
  have htensor (t : ℝ) :
      IsRealTensor (Fin.append g (fun j => shiftProbe (t • v) (f j)))
        (T.compSubConstCLM ℝ (u t)) := by
    intro x
    rw [SchwartzMap.compSubConstCLM_apply, hT]
    simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, Pi.sub_apply, u,
      sub_zero, shiftProbe_apply]
  exact ((M (r + s)).continuous.comp ((continuous_schwartz_shift T).comp hu)).congr
    (fun t => hM.apply_realTensor (htensor t))

/-- A joint distribution representing the field moments makes the translated polynomial
kernel continuous in the translation parameter. -/
theorem continuous_translatedPolynomialKernel {μ : FieldLaw} {M : MomentDistribution}
    (hM : RepresentsFieldMoments μ M) (m : FieldMirror) (v : Point 2)
    {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ) (f : (i : Fin k) → Fin (n i) → RealTest) :
    Continuous (translatedPolynomialKernel μ m v c f) := by
  have hI (l : ℕ) (g : Fin l → RealTest) := (hM l g).1
  have hsum (t : ℝ) := mirrorPolynomialPair_eq_sum μ hI c
    (fun i j => shiftProbe (t • v) (f i j)) (fun i j => m.reflectTest (f i j))
  change Continuous (fun t : ℝ => mirrorPolynomialPair μ c
    (fun i j => shiftProbe (t • v) (f i j)) (fun i j => m.reflectTest (f i j)))
  simp_rw [hsum]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_mixedMoment_append_shift hM
      (fun l => m.reflectTest (f i l)) (f j) v)

/-- A weighted cutoff sequence with convergence of mixed moments supplies the
joint representative needed for continuity of the tangent kernel. -/
theorem continuous_translatedPolynomialKernel_of_tangent {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a)
    (hw : WeightedCorrelationGrowth ν p a) (hm : ProbeMomentsConverge ν p a μ)
    (m : FieldMirror) (v : Point 2) {k : ℕ} {n : Fin k → ℕ}
    (c : Fin k → ℂ) (f : (i : Fin k) → Fin (n i) → RealTest) :
    Continuous (translatedPolynomialKernel μ m v c f) := by
  obtain ⟨l, hl, hle, M, hc⟩ := exists_ultrafilter_cutoffJointConvergence ha.1 hw
  let : l.NeBot := hl
  have hmag : ∀ᶠ j in atTop, IsMagnetizationAtMesh (a j) :=
    Eventually.of_forall fun j => isMagnetizationAtMesh (ha.1 j)
  exact continuous_translatedPolynomialKernel
    (CutoffJointConvergenceAlong.representsFieldMoments hc hle hmag hm) m v c f

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
