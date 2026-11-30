module

public import NonzeroQFT.MirrorField
public import NonzeroQFT.Euclidean
import NonzeroQFT.OSTensorPower
import NonzeroQFT.OSCutoffProduct

/-! Stationary mixed moments and the reflected correlation of a translated polynomial. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom MeasureTheory Filter
open scoped Topology

/-- Translating a smearing by `v` sends its support to the translate of its support by `v`. -/
def shiftProbe (v : Point 2) (f : RealTest) : RealTest := f.compSubConstCLM ℝ v

@[simp] theorem shiftProbe_apply (v : Point 2) (f : RealTest) (x : Point 2) :
    shiftProbe v f x = f (x - v) := rfl

/-- Translation invariance of every smeared moment, without a rotational hypothesis. -/
def TranslationInvariantMoments (μ : FieldLaw) : Prop :=
  ∀ (n : ℕ) (f : Fin n → RealTest) (v : Point 2),
    mixedMoment μ (fun i => shiftProbe v (f i)) = mixedMoment μ f

theorem translationInvariantMoments_of_tangent (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (hm : ProbeMomentsConverge ν p a μ) : TranslationInvariantMoments μ := by
  intro n f v
  obtain ⟨F,hF⟩ := exists_realTensor n f
  obtain ⟨G,hG⟩ := exists_realTensor n (fun i => shiftProbe v (f i))
  have hFG (x : Config 2 n) : G x = F (fun i => x i + -v) := by
    rw [hG,hF]; rfl
  have hd := vanishingTranslationDefect ν p ha hw n (-v) F G hFG
  have hlim (g : Fin n → RealTest) (T : Test 2 n) (hT : ∀ x, T x = (∏ i, g i (x i) : ℝ)) :
      Tendsto (fun j => cutoffJointMoment ν p (a j) n T) atTop (𝓝 (mixedMoment μ g : ℂ)) := by
    apply ((Complex.continuous_ofReal.tendsto _).comp (hm n g).2.2).congr
    intro j
    exact (cutoffJointMoment_eq_mixedMoment ν p (isMagnetizationAtMesh (ha.1 j)) g T hT).symm
  exact Complex.ofReal_injective (sub_eq_zero.mp (tendsto_nhds_unique
    ((hlim _ G hG).sub (hlim _ F hF)) hd))

/-- The reflected pairing of a positive-side polynomial with its translate by `t • v`. -/
def translatedPolynomialKernel (μ : FieldLaw) (m : FieldMirror) (v : Point 2)
    {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ) (f : (i : Fin k) → Fin (n i) → RealTest)
    (t : ℝ) : ℂ :=
  mirrorPolynomialPair μ c (fun i j => shiftProbe (t • v) (f i j)) (fun i j => m.reflectTest (f i j))

/-- Forward translation along this direction keeps every positive-side smearing on
the positive side, and reflection reverses the translation. -/
structure IsForwardNormal (m : FieldMirror) (v : Point 2) : Prop where
  reflected : m.reflect v = -v
  forward : ∀ t : ℝ, 0 ≤ t → ∀ x : Point 2, m.level x ≤ 0 → m.level (x - t • v) ≤ 0

/-- Stationarity combines a left and a right translation into their sum. -/
theorem mixedMoment_reflect_shift_append {μ : FieldLaw} (hT : TranslationInvariantMoments μ)
    (m : FieldMirror) {v : Point 2} (hv : m.reflect v = -v) {k l : ℕ}
    (f : Fin k → RealTest) (g : Fin l → RealTest) (s t : ℝ) :
    mixedMoment μ (Fin.append (fun i => m.reflectTest (shiftProbe (s • v) (f i)))
      (fun j => shiftProbe (t • v) (g j))) =
      mixedMoment μ (Fin.append (fun i => m.reflectTest (f i))
        (fun j => shiftProbe ((s + t) • v) (g j))) := by
  let F := Fin.append (fun i => m.reflectTest (shiftProbe (s • v) (f i)))
      (fun j => shiftProbe (t • v) (g j))
  refine (hT _ F (s • v)).symm.trans ?_
  congr 1
  funext q
  refine Fin.addCases (fun i => ?_) (fun j => ?_) q
  · apply SchwartzMap.ext
    intro x
    simp only [F, Fin.append_left, shiftProbe_apply, FieldMirror.reflectTest_apply,
      map_sub, map_smul, hv, smul_neg]
    congr 1
    abel
  · apply SchwartzMap.ext
    intro x
    simp only [F, Fin.append_right, shiftProbe_apply, add_smul]
    congr 1
    abel

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
