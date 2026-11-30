module

public import NonzeroQFT.HankelHalfPlane
public import NonzeroQFT.HankelPolarization
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Bounded holomorphic continuation of a relative axial translation of two smeared clusters. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory OsterwalderSchraderAxiom

/-- Independent polynomials in a fixed finite family of positive-half monomials
have a bounded holomorphic cross-correlation at complex relative displacements. -/
theorem exists_holomorphic_crossPolynomialPacket (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (hm : ProbeMomentsConverge ν p a μ) (m : FieldMirror) {v : Point 2} (hv : IsForwardNormal m v)
    {k : ℕ} {n : Fin k → ℕ} (b c : Fin k → ℂ) (f : (i : Fin k) → Fin (n i) → RealTest)
    (hf : ∀ i j x, m.level x ≤ 0 → f i j x = 0) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z | 0 < z.re} ∧
      (∀ t : ℝ, 0 < t → G t = translatedPolynomialCrossKernel μ m v b c f t) ∧
      ∀ z, 0 < z.re → ‖G z‖ ≤ (translatedPolynomialKernel μ m v b f 0).re +
        (translatedPolynomialKernel μ m v c f 0).re := by
  refine exists_holomorphic_crossPacket_of_diagonal_bound μ m v (fun l g => (hm l g).1) f (fun d => ?_) b c
  obtain ⟨ρ, G, _, hG, ht, hz⟩ := exists_holomorphic_polynomialPacket ν p ha hw hm m hv d f hf
  exact ⟨G, hG, fun t h => ht t h.le, fun z h => (hz z h).1.trans (hz z h).2⟩

/-- For two finite smeared clusters separated by a native mirror, translating the right
cluster farther into its half-space has a bounded holomorphic continuation to positive
complex time. The two clusters may have different cardinalities, including zero. -/
theorem exists_holomorphic_cluster_shift (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (hm : ProbeMomentsConverge ν p a μ) (m : FieldMirror) {v : Point 2} (hv : IsForwardNormal m v)
    {k l : ℕ} (f : Fin k → RealTest) (g : Fin l → RealTest)
    (hf : ∀ i x, m.level x ≤ 0 → f i x = 0) (hg : ∀ i x, m.level x ≤ 0 → g i x = 0) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z | 0 < z.re} ∧
      (∀ t : ℝ, 0 < t → G t = (mixedMoment μ (Fin.append (fun i => m.reflectTest (f i))
          (fun j => shiftProbe (t • v) (g j))) : ℂ)) ∧
      ∀ z, 0 < z.re → ‖G z‖ ≤ mixedMoment μ (Fin.append (fun i => m.reflectTest (f i)) f) +
        mixedMoment μ (Fin.append (fun i => m.reflectTest (g i)) g) := by
  let n : Fin 2 → ℕ := Fin.cases k (fun _ => l)
  let F : (i : Fin 2) → Fin (n i) → RealTest := Fin.cases f (fun _ => g)
  have hF (i : Fin 2) : ∀ j x, m.level x ≤ 0 → F i j x = 0 :=
    Fin.cases (hf) (fun _ => hg) i
  obtain ⟨G,hG,ht,hB⟩ := exists_holomorphic_crossPolynomialPacket ν p ha hw hm m hv
    (![1, 0] : Fin 2 → ℂ) (![0, 1] : Fin 2 → ℂ) F hF
  refine ⟨G,hG,fun t hp => (ht t hp).trans ?_,fun z hz => (hB z hz).trans_eq ?_⟩
  · simp [translatedPolynomialCrossKernel, Fin.sum_univ_two, F]
    rfl
  · simp [translatedPolynomialKernel, mirrorPolynomialPair_eq_sum μ (fun j h => (hm j h).1),
      Fin.sum_univ_two, F, shiftProbe]
    rfl

/-- A genuine support gap moves the analytic boundary to negative real time.
In particular the mixed moment at zero displacement lies inside the holomorphy domain.
Here a backward translation of the right cluster by `δ` still leaves it on the positive
side of the mirror. -/
theorem exists_holomorphic_cluster_shift_of_gap (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (hm : ProbeMomentsConverge ν p a μ) (m : FieldMirror) {v : Point 2} (hv : IsForwardNormal m v)
    {k l : ℕ} (f : Fin k → RealTest) (g : Fin l → RealTest) {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ i x, m.level x ≤ 0 → f i x = 0)
    (hgap : ∀ j x, m.level x ≤ 0 → g j (x + δ • v) = 0) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z | -δ < z.re} ∧ AnalyticAt ℂ G 0 ∧
      (∀ t : ℝ, -δ < t → G t = (mixedMoment μ (Fin.append (fun i => m.reflectTest (f i))
          (fun j => shiftProbe (t • v) (g j))) : ℂ)) ∧
      ∀ z, -δ < z.re → ‖G z‖ ≤ mixedMoment μ (Fin.append (fun i => m.reflectTest (f i)) f) +
        mixedMoment μ (Fin.append (fun j => m.reflectTest (shiftProbe (-(δ • v)) (g j)))
          (fun j => shiftProbe (-(δ • v)) (g j))) := by
  let g' (j : Fin l) := shiftProbe (-(δ • v)) (g j)
  have hg' (j : Fin l) (x : Point 2) (hx : m.level x ≤ 0) : g' j x = 0 := by
    simpa only [g', shiftProbe_apply, sub_neg_eq_add] using hgap j x hx
  obtain ⟨G,hG,ht,hB⟩ := exists_holomorphic_cluster_shift ν p ha hw hm m hv f g' hf hg'
  have hpos {z : ℂ} (hz : -δ < z.re) : 0 < (z + (δ : ℂ)).re := by
    simpa only [Complex.add_re, Complex.ofReal_re] using (show 0 < z.re + δ by linarith)
  have hd : DifferentiableOn ℂ (fun z : ℂ => G (z + (δ : ℂ))) {z | -δ < z.re} :=
    hG.comp (differentiable_id.add_const _).differentiableOn (fun _ hz => hpos hz)
  have hopen : IsOpen {z : ℂ | -δ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine ⟨_, hd, hd.analyticOnNhd hopen 0 (by simpa using neg_lt_zero.mpr hδ), ?_,
    fun z hz => hB _ (hpos hz)⟩
  intro t htδ
  rw [← Complex.ofReal_add, ht (t + δ) (by linarith)]
  have heq (j : Fin l) : shiftProbe ((t + δ) • v) (g' j) = shiftProbe (t • v) (g j) := by
    apply SchwartzMap.ext
    intro x
    simp only [g', shiftProbe_apply, add_smul, sub_neg_eq_add]
    congr 1
    abel
  simp only [heq]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
