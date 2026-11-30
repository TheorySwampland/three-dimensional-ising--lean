module

public import NonzeroQFT.SpectralYukawa
public import NonzeroQFT.SpectralPacketCovariance
public import NonzeroQFT.SpectralBranchCenter

/-! The Yukawa Fourier estimates and native reflection labels for the actual
polynomial correlations of a critical tangent. -/

@[expose] public section

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory OsterwalderSchraderAxiom NonzeroQFT

/-- Physical transverse Fourier transform of the regularized polynomial correlation.
The frame locates the signed time and transverse position in the physical spacetime. -/
def spectralPacketYukawaFourier (μ : FieldLaw) {G : Type*} {k : ℕ} {n : Fin k → ℕ}
    (c : Fin k → ℂ) (F : G → (i : Fin k) → Fin (n i) → RealTest)
    (frame : ℝ × EuclideanSpace ℝ (Fin 2) → Point 2) (mass t : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (g h : G) : ℂ :=
  yukawaCorrelationFourier (fun t y => spectralPacketCorrelation μ c F (frame (t, y)) g h) mass t p

/-- In (A6), one constant controls all real times and transverse momenta,
uniformly over the finite family of polynomial labels. -/
theorem exists_bound_spectralPacketYukawaFourier_of_tangent (ν : CriticalState)
    (probe : NormalizationProbe) {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a)
    (hw : WeightedCorrelationGrowth ν probe a) (hm : ProbeMomentsConverge ν probe a μ)
    {G : Type*} [Finite G] {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ)
    (F : G → (i : Fin k) → Fin (n i) → RealTest)
    (frame : ℝ × EuclideanSpace ℝ (Fin 2) → Point 2) :
    ∃ K : ℝ, ∀ (mass : ℝ), 0 < mass → ∀ t p g h,
      ‖spectralPacketYukawaFourier μ c F frame mass t p g h‖ ≤
        K / (2 * mass) * Real.exp (-mass * |t|) := by
  obtain ⟨K, hK⟩ := exists_bound_spectralPacketCorrelation_of_tangent ν probe ha hw hm c F
  exact ⟨K, fun mass hmass t p g h => norm_yukawaCorrelationFourier_le _
    hmass (fun s y => hK (frame (s, y)) g h) t p⟩

/-- The actual transverse transform is jointly continuous in time and momentum. -/
theorem continuous_spectralPacketYukawaFourier_of_tangent (ν : CriticalState)
    (probe : NormalizationProbe) {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a)
    (hw : WeightedCorrelationGrowth ν probe a) (hm : ProbeMomentsConverge ν probe a μ)
    {G : Type*} [Finite G] {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ)
    (F : G → (i : Fin k) → Fin (n i) → RealTest)
    (frame : ℝ × EuclideanSpace ℝ (Fin 2) → Point 2) (hframe : Continuous frame)
    {mass : ℝ} (hmass : 0 < mass) (g h : G) :
    Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
      spectralPacketYukawaFourier μ c F frame mass q.1 q.2 g h := by
  obtain ⟨K, hK⟩ := exists_bound_spectralPacketCorrelation_of_tangent ν probe ha hw hm c F
  exact continuous_yukawaCorrelationFourier _ hmass (fun t y => hK (frame (t, y)) g h)
    ((continuous_spectralPacketCorrelation_of_tangent ha hw hm c F g h).comp hframe)

/-- Reversing time in the native mirror frame relabels both matrix indices. -/
theorem FieldMirror.tangent_spectralPacketYukawaFourier_reflect (m : FieldMirror) {β : ℝ}
    {ν : ProbabilityMeasure SpinConfiguration} (hν : IsFreeBoundaryState β ν)
    {probe : NormalizationProbe} {a : ℕ → ℝ} {μ : FieldLaw} (ha : ∀ j, 0 < a j)
    (hm : ProbeMomentsConverge ν probe a μ) {G : Type*} {k : ℕ} {n : Fin k → ℕ}
    (c : Fin k → ℂ) (F : G → (i : Fin k) → Fin (n i) → RealTest)
    (ρ : G → G) (hρ : ∀ g i j, m.reflectTest (F g i j) = F (ρ g) i j)
    (frame : ℝ × EuclideanSpace ℝ (Fin 2) → Point 2)
    (hframe : ∀ t y, frame (-t, y) = m.reflect (frame (t, y)))
    (mass t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (g h : G) :
    spectralPacketYukawaFourier μ c F frame mass (-t) p g h =
      spectralPacketYukawaFourier μ c F frame mass t p (ρ g) (ρ h) := by
  unfold spectralPacketYukawaFourier yukawaCorrelationFourier
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [hframe, yukawaSlice, neg_sq,
    m.tangent_spectralPacketCorrelation_reflect hν ha hm c F ρ hρ]

/-- Each entry of the actual regularized transform is integrable against the
real-time Fourier phase in (A8). -/
theorem integrable_spectralPacketYukawaFourier_of_tangent (ν : CriticalState)
    (probe : NormalizationProbe) {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a)
    (hw : WeightedCorrelationGrowth ν probe a) (hm : ProbeMomentsConverge ν probe a μ)
    {G : Type*} [Finite G] {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ)
    (F : G → (i : Fin k) → Fin (n i) → RealTest)
    (frame : ℝ × EuclideanSpace ℝ (Fin 2) → Point 2) (hframe : Continuous frame)
    {mass : ℝ} (hmass : 0 < mass) (p : EuclideanSpace ℝ (Fin 2)) (g h : G) (q : ℝ) :
    Integrable (fun t => spectralBranchPhase q t *
      spectralPacketYukawaFourier μ c F frame mass t p g h) := by
  obtain ⟨K, hK⟩ := exists_bound_spectralPacketYukawaFourier_of_tangent ν probe ha hw hm c F frame
  have hc := continuous_spectralPacketYukawaFourier_of_tangent
    ν probe ha hw hm c F frame hframe hmass g h
  exact integrable_spectralBranchPhase_of_decay hmass
    (hc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (fun t => hK mass hmass t p g h) q

end ConstructiveQFT.Model.Ising3D.ScalingLimit
