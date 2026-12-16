module

public import UniqueCFT.Lattice.PlaneTrace.Uniform
public import UniqueCFT.Lattice.Reserve.Overlap
import IsingI.Auxiliary

/-!
# Nontrivial magnetic information in every open planar patch

A sequence of tests supported in thinner neighborhoods has uniformly
bounded second moments. A single remote positive test detects them
with a uniformly positive pairing. Its projection onto the intersection
of the decreasing local subspaces is therefore nonconstant.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory Metric QFTInfra.Foundation PlaneRemoval Coupling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

namespace PlaneTrace

theorem Thin.germ {f : RealTest} {z : ℂ} {r w R : ℝ} {j : ℕ}
    (h : Thin f (planeLift z) r w) (hr : 0 < r) (hR : 2*r < R)
    (hw : 0 ≤ w) (hj : w < germWidth j) :
    tsupport ⇑f ⊆ germNeighborhood (ball z R) j := by
  have hc : tsupport ⇑f ⊆ closedBall (planeLift z) r :=
    closure_minimal h.unit.support isClosed_closedBall
  have ht : tsupport ⇑f ⊆ {y | dist (y 0) (planeLift z 0) ≤ w} :=
    closure_minimal (fun y hy => h.time y hy)
      (isClosed_le ((continuous_apply 0).dist continuous_const) continuous_const)
  intro y hy
  let u : ℂ := ⟨y 1,y 2⟩
  have he := (dist_pi_le_iff hr.le).mp (mem_closedBall.mp (hc hy))
  have hu : u ∈ ball z R := by
    rw [mem_ball,dist_eq_norm]
    refine lt_of_le_of_lt ((Complex.norm_le_abs_re_add_abs_im _).trans ?_) hR
    rw [two_mul,Complex.sub_re,Complex.sub_im]
    exact add_le_add ((Real.dist_eq _ _).ge.trans (he 1)) ((Real.dist_eq _ _).ge.trans (he 2))
  refine mem_thickening_iff.mpr ⟨_,Set.mem_image_of_mem planeLift hu,
    lt_of_le_of_lt ((dist_pi_le_iff hw).mpr ?_) hj⟩
  intro i
  fin_cases i
  · exact ht hy
  · exact (show dist (y 1) (y 1) ≤ w by simpa using hw)
  · exact (show dist (y 2) (y 2) ≤ w by simpa using hw)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel}

theorem exists_tests (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (z : ℂ) (R : ℝ) (hR : 0 < R) :
    ∃ (g : RealTest) (C d : ℝ), 0 < C ∧ 0 < d ∧ ∀ j,
      ∃ f : RealTest, HasCompactSupport ⇑f ∧
        tsupport ⇑f ⊆ germNeighborhood (ball z R) j ∧
        second μ f ≤ C ∧ d ≤ joint μ g f := by
  obtain ⟨A,hA,ha⟩ := thin_uniform hμ hK
  let r := min (R/3) (1/3 : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : 2*r < R := by linarith only [hR,show r ≤ R/3 from min_le_left _ _]
  have hr₂ : 3*r ≤ 1 := by linarith only [show r ≤ 1/3 from min_le_right _ _]
  let x := planeLift z
  let y : Point 2 := ![1,z.re,z.im]
  have hd : 3*r ≤ dist y x := by
    have he : dist (1:ℝ) 0 = 1 := by norm_num
    exact hr₂.trans (he.ge.trans (dist_le_pi_dist y x 0))
  have hp : 0 < 2 * (dist y x + 2*r) := by positivity
  refine ⟨bump y r hr,A / weight r,radial K _,div_pos hA (weight_pos hr),
    TwoPoint.radial_pos hμ hK hp,?_⟩
  intro j
  have ht : Tendsto (fun n : ℕ => shrink^n*r) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one shrink_pos.le shrink_lt).mul_const r
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const (germWidth_pos j)).exists
  obtain ⟨f,hf,hb⟩ := ha n x r hr (by linarith only [hr₂])
  exact ⟨f,hf.unit.hasCompactSupport,hf.germ hr hr₁ (mul_nonneg (pow_nonneg shrink_pos.le n) hr.le)
    hn,hb,(joint_bounds hμ hK (bump_unit _ _ _) hf.unit hr hd).1⟩

end PlaneTrace

/-- Every normalized limiting law has a nontrivial time-zero event in
each positive-radius planar ball. No fixed-point hypothesis is used. -/
theorem localGerm_nontrivial {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (z : ℂ) (r : ℝ) (hr : 0 < r) :
    ∃ A : Set TemperedField, MeasurableSet[localGerm (ball z r)] A ∧
      μ.toMeasure A ≠ 0 ∧ μ.toMeasure Aᶜ ≠ 0 := by
  obtain ⟨_,hK⟩ := EuclideanField.subsequential_limit_has_correlation_kernel ν p a μ hμ
  obtain ⟨g,C,d,hC,hd,h⟩ := PlaneTrace.exists_tests hμ hK z r hr
  exact localGerm_nontrivial_of_test hμ isBounded_ball g hC hd h

/-- The same conclusion for an arbitrary patch with nonempty interior. -/
theorem localGerm_nontrivial_of_interior {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} (hμ : IsSubsequentialScalingLimit ν p a μ)
    {U : Set ℂ} (hU : (interior U).Nonempty) :
    ∃ A : Set TemperedField, MeasurableSet[localGerm U] A ∧
      μ.toMeasure A ≠ 0 ∧ μ.toMeasure Aᶜ ≠ 0 := by
  obtain ⟨z,hz⟩ := hU
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  obtain ⟨A,hm,ha,hc⟩ := localGerm_nontrivial hμ z r hr
  exact ⟨A,localGerm_mono hs A hm,ha,hc⟩

end UniqueCFT
end
