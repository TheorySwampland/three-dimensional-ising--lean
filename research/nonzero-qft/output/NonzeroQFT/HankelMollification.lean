module

public import NonzeroQFT.HankelBump
public import NonzeroQFT.HankelMirrorVolume
public import NonzeroQFT.HankelSeparatedBall
public import NonzeroQFT.HankelSeparatedBound
import NonzeroQFT.OS
import NonzeroQFT.MomentWeighted
import NonzeroQFT.WickGrowth
import NonzeroQFT.CurrentStep

/-! Uniform holomorphic continuation of mollified separated Ising moment clusters. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory OsterwalderSchraderAxiom Filter Set
open scoped Topology

/-- The OS square of a separated positive cluster of mass-one probes has a common
upper bound at all sufficiently small radii. The bound comes from the limiting
joint measure of the reciprocal Ising mesh. -/
theorem exists_reflected_endpoint_bound (ν : CriticalState) {N : ℕ → ℕ} {μ : FieldLaw}
    (ha : IsMesh (fun j => (N j : ℝ)⁻¹))
    (hw : WeightedCorrelationGrowth ν selectionProbe (fun j => (N j : ℝ)⁻¹))
    (hm : ProbeMomentsConverge ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    (m : FieldMirror) {k : ℕ} (x : Fin k → Point 2)
    (hx : Function.Injective (Fin.append (fun i => m.reflect.symm (x i)) x)) :
    ∃ r > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ f : Fin k → RealTest, (∀ i, IsUnitBumpAt (f i) (x i) r) →
      mixedMoment μ (Fin.append (fun i => m.reflectTest (f i)) f) ≤ C := by
  obtain ⟨l, hl, hle, M, hc⟩ := exists_ultrafilter_cutoffJointConvergence ha.1 hw
  let : l.NeBot := hl
  have hconv : CutoffJointConvergenceAlong ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) M l := hc
  have hrep := hconv.representsFieldMoments hle
    (Eventually.of_forall fun j => isMagnetizationAtMesh (ha.1 j)) hm
  obtain ⟨r, hr, R, δ, hδ, hregion⟩ := exists_separated_reflected_product_support m x hx
  obtain ⟨C,hC,hbound⟩ := hconv.exists_mixedMoment_le_of_separated_massOne hle ha hrep (k+k) R δ hδ
  refine ⟨r, hr, C, hC, fun f hf => hbound _ ?_ ?_ ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · simp only [Fin.append_left, FieldMirror.reflectTest_apply]
      exact fun y => (hf i).nonneg (m.reflect y)
    · simp only [Fin.append_right]
      exact (hf i).nonneg
  · refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · simpa only [Fin.append_left, m.integral_reflectTest] using (hf i).mass
    · simpa only [Fin.append_right] using (hf i).mass
  · intro y hy
    apply hregion f (fun i => (hf i).support)
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hy i

/-- All sufficiently narrow unit-mass bumps at the given centers admit holomorphic
continuations on the same half-plane and with the same upper bound. The right
cluster moves along the specified forward direction. The left cluster is reflected. -/
def UniformMollifiedClusterExtension (μ : FieldLaw) (m : FieldMirror) (v : Point 2)
    {k l : ℕ} (x : Fin k → Point 2) (y : Fin l → Point 2) (δ r B : ℝ) : Prop :=
  ∀ (f : Fin k → RealTest) (g : Fin l → RealTest),
    (∀ i, IsUnitBumpAt (f i) (x i) r) → (∀ j, IsUnitBumpAt (g j) (y j) r) →
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z | -δ < z.re} ∧ AnalyticAt ℂ G 0 ∧
      (∀ t : ℝ, -δ < t → G t = (mixedMoment μ (Fin.append (fun i => m.reflectTest (f i))
          (fun j => shiftProbe (t • v) (g j))) : ℂ)) ∧ ∀ z, -δ < z.re → ‖G z‖ ≤ B

/-- The canonical radius-`ε` unit-mass mollifiers share the bound and the holomorphy
domain all the way down to arbitrarily small positive radii. -/
theorem UniformMollifiedClusterExtension.unitBumpTest {μ : FieldLaw} {m : FieldMirror} {v : Point 2}
    {k l : ℕ} {x : Fin k → Point 2} {y : Fin l → Point 2} {δ r B : ℝ}
    (h : UniformMollifiedClusterExtension μ m v x y δ r B)
    {ε : ℝ} (hε : 0 < ε) (hεr : ε ≤ r) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z | -δ < z.re} ∧ AnalyticAt ℂ G 0 ∧
      (∀ t : ℝ, -δ < t → G t = (mixedMoment μ (Fin.append
        (fun i => m.reflectTest (unitBumpTest (x i) ε hε))
        (fun j => shiftProbe (t • v) (unitBumpTest (y j) ε hε))) : ℂ)) ∧
      ∀ z, -δ < z.re → ‖G z‖ ≤ B :=
  h _ _ (fun i => (isUnitBumpAt_unitBumpTest (x i) ε hε).mono hεr)
    (fun j => (isUnitBumpAt_unitBumpTest (y j) ε hε).mono hεr)

/-- At every fixed positive separation of reflected endpoint centers, some common room,
smearing radius, and modulus bound work for the whole family of mollified translations.
No rotational hypothesis or regularity assumption on the separated densities is used. -/
theorem exists_uniform_mollified_cluster_extension (ν : CriticalState) {N : ℕ → ℕ} {μ : FieldLaw}
    (ha : IsMesh (fun j => (N j : ℝ)⁻¹))
    (hw : WeightedCorrelationGrowth ν selectionProbe (fun j => (N j : ℝ)⁻¹))
    (hm : ProbeMomentsConverge ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    (m : FieldMirror) {v : Point 2} (hv : IsForwardNormal m v)
    {k l : ℕ} (x : Fin k → Point 2) (y : Fin l → Point 2)
    (hx : ∀ i, 0 < m.level (x i)) (hy : ∀ i, 0 < m.level (y i))
    (hxsep : Function.Injective (Fin.append (fun i => m.reflect.symm (x i)) x))
    (hysep : Function.Injective (Fin.append (fun j => m.reflect.symm (y j)) y)) :
    ∃ δ > (0 : ℝ), ∃ r > (0 : ℝ), ∃ B ≥ (0 : ℝ), UniformMollifiedClusterExtension μ m v x y δ r B := by
  obtain ⟨δ,hδ,hy',hysep'⟩ := m.exists_separated_backshift y v hy hysep
  let Y (j : Fin l) := y j - δ • v
  obtain ⟨r₁, hr₁, B₁, hB₁, hleft⟩ := exists_reflected_endpoint_bound ν ha hw hm m x hxsep
  obtain ⟨r₂, hr₂, B₂, hB₂, hright⟩ := exists_reflected_endpoint_bound ν ha hw hm m Y hysep'
  obtain ⟨s₁, hs₁, hpos₁⟩ := m.exists_positive_center_radius x hx
  obtain ⟨s₂, hs₂, hpos₂⟩ := m.exists_positive_center_radius Y hy'
  let r := min (min r₁ r₂) (min s₁ s₂)
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (lt_min hs₁ hs₂)
  have hr₁' : r ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₂' : r ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hs₁' : r ≤ s₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hs₂' : r ≤ s₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,hδ,r,hr,B₁+B₂,add_nonneg hB₁ hB₂, ?_⟩
  intro f g hf hg
  let g' (j : Fin l) := shiftProbe (-(δ • v)) (g j)
  have hg' (j : Fin l) : IsUnitBumpAt (g' j) (Y j) r := by
    refine ⟨fun z => (hg j).nonneg _, ?_, ?_⟩
    · exact (integral_shiftProbe _ _).trans (hg j).mass
    · simpa only [Y, sub_eq_add_neg] using support_shiftProbe_subset_closedBall (-(δ • v)) (hg j).support
  have hside (i : Fin k) (z : Point 2) (hz : m.level z ≤ 0) : f i z = 0 := by
    by_contra h
    exact (not_lt_of_ge hz) (hpos₁ i z (((hf i).mono hs₁').support h))
  have hgap (j : Fin l) (z : Point 2) (hz : m.level z ≤ 0) : g j (z + δ • v) = 0 := by
    by_contra h
    have h' : g' j z ≠ 0 := by simpa [g'] using h
    exact (not_lt_of_ge hz) (hpos₂ j z (((hg' j).mono hs₂').support h'))
  obtain ⟨G,hG,h0,ht,hB⟩ := exists_holomorphic_cluster_shift_of_gap ν selectionProbe
    ha hw hm m hv f g hδ hside hgap
  refine ⟨G,hG,h0,ht,fun z hz => (hB z hz).trans ?_⟩
  exact add_le_add (hleft f (fun i => (hf i).mono hr₁')) (hright g' (fun j => (hg' j).mono hr₂'))

/-- Every weak subsequential tangent of the critical probe-normalized field on reciprocal
integer meshes has uniformly bounded holomorphic mollified cluster shifts. The finite-box
Wick theorem supplies the moment estimates; local domination of the separated joint measure
supplies the two endpoint bounds. -/
theorem IsProbeTangent.uniform_mollified_cluster_extension {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    (m : FieldMirror) {v : Point 2} (hv : IsForwardNormal m v)
    {k l : ℕ} (x : Fin k → Point 2) (y : Fin l → Point 2)
    (hx : ∀ i, 0 < m.level (x i)) (hy : ∀ i, 0 < m.level (y i))
    (hxsep : Function.Injective (Fin.append (fun i => m.reflect.symm (x i)) x))
    (hysep : Function.Injective (Fin.append (fun j => m.reflect.symm (y j)) y)) :
    ∃ δ > (0 : ℝ), ∃ r > (0 : ℝ), ∃ B ≥ (0 : ℝ), UniformMollifiedClusterExtension μ m v x y δ r B := by
  have hp (j : ℕ) : 0 < N j := Nat.cast_pos.mp (inv_pos.mp (ht.1.1 j))
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hp
  exact exists_uniform_mollified_cluster_extension ν ht.1 hw
    (ht.probeMomentsConverge (hw.uniformProbeMomentBounds ht.1.1)) m hv x y hx hy hxsep hysep

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
