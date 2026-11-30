module

public import NonzeroQFT.SpectralPacketCorrelation
public import NonzeroQFT.SpectralPacketOrbit

/-! Reflection covariance of the ordinary correlations of a finite cubic polynomial orbit. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory OsterwalderSchraderAxiom

/-- Reflecting the spatial displacement relabels both arguments of the ordinary
polynomial correlation on any family closed under the native reflection. -/
theorem FieldMirror.tangent_spectralPacketCorrelation_reflect (m : FieldMirror) {β : ℝ}
    {ν : ProbabilityMeasure SpinConfiguration} (hν : IsFreeBoundaryState β ν)
    {p : NormalizationProbe} {a : ℕ → ℝ} {μ : FieldLaw} (ha : ∀ j, 0 < a j)
    (hm : ProbeMomentsConverge ν p a μ) {G : Type*} {k : ℕ} {n : Fin k → ℕ}
    (c : Fin k → ℂ) (F : G → (i : Fin k) → Fin (n i) → RealTest)
    (ρ : G → G) (hρ : ∀ g i j, m.reflectTest (F g i j) = F (ρ g) i j)
    (x : Point 2) (g h : G) :
    spectralPacketCorrelation μ c F (m.reflect x) g h =
      spectralPacketCorrelation μ c F x (ρ g) (ρ h) := by
  have hI (l : ℕ) (f : Fin l → RealTest) := (hm l f).1
  simp only [spectralPacketCorrelation, mirrorPolynomialPair_eq_sum μ hI]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hmoment := m.tangent_mixedMoment_reflect hν ha hm
    (Fin.append (F g i) (fun l => shiftProbe (m.reflect x) (F h j l)))
  have htests :
      (fun q => m.reflectTest
        (Fin.append (F g i) (fun l => shiftProbe (m.reflect x) (F h j l)) q)) =
      Fin.append (F (ρ g) i) (fun l => shiftProbe x (F (ρ h) j l)) := by
    funext q
    refine Fin.addCases (fun l => ?_) (fun l => ?_) q
    · simpa only [Fin.append_left] using hρ g i l
    · simp only [Fin.append_right, ← hρ h j l]
      apply SchwartzMap.ext
      intro y
      simp only [FieldMirror.reflectTest_apply, shiftProbe_apply, map_sub]
  rw [htests] at hmoment
  rw [hmoment]

/-- The ordinary correlation of the actual finite orbit satisfies cubic reflection
covariance with simultaneous relabeling on its left and right indices. -/
theorem CubicLabel.spectralPacketCorrelation_reflect (r : CubicLabel) (m : FieldMirror)
    (hr : ∀ x : Point 2, r.pointEquiv x = m.reflect x) {β : ℝ}
    {ν : ProbabilityMeasure SpinConfiguration} (hν : IsFreeBoundaryState β ν)
    {p : NormalizationProbe} {a : ℕ → ℝ} {μ : FieldLaw} (ha : ∀ j, 0 < a j)
    (hm : ProbeMomentsConverge ν p a μ) {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ)
    (f : (i : Fin k) → Fin (n i) → RealTest) (x : Point 2) (g h : CubicLabel) :
    spectralPacketCorrelation μ c (CubicLabel.orbitFamily f) (m.reflect x) g h =
      spectralPacketCorrelation μ c (CubicLabel.orbitFamily f) x
        (r.orbitLabelEquiv g) (r.orbitLabelEquiv h) :=
  m.tangent_spectralPacketCorrelation_reflect hν ha hm c (CubicLabel.orbitFamily f)
    r.orbitLabelEquiv (r.reflectTest_orbitFamily m hr f) x g h

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
