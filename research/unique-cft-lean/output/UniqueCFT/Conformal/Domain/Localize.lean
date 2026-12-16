module

public import UniqueCFT.Conformal.Domain.FitEdge
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! The geometric information needed for the joint graph approximation
consists of two ordinary open sets of translations. One puts a smaller
algebra into the given algebra and the other puts it into its commutant.
The same two inclusions work for every bounded local approximant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Fits

open QFTInfra.Foundation QFTInfra.WightmanAxiom Filter Geometry.Wedge Axes MeasureTheory
open scoped Topology ContDiff

variable {R : WightmanFamily 2} {M N : VonNeumannAlgebra (GNS.space R)}
    {A : ℕ → GNS.space R →L[ℂ] GNS.space R}
    {V : LocalAlgebra (GNS.vacuum R)} {f : ℝ → ℝ}

theorem spacelike (h : Fits M N.commutant) (ha : ∀ j, A j ∈ M)
    (hf : ∀ s ∈ tsupport f, |s| ≤ 1) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ j, SpacelikeBox (realFrame R) N (GNS.vacuum R) (A j) f u := by
  obtain ⟨a, b, c, r, hr, hb⟩ := h.box
  have hhalf : 0 < r/2 := half_pos hr
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds hhalf : ∀ᶠ u : ℝ in 𝓝 0, u < r/2).filter_mono nhdsWithin_le_nhds]
    with u (hu : 0 < u) hu'
  intro j
  refine ⟨a-r/2, a+r/2, b-r/2, b+r/2, c-r/2, c+r/2,
    by linarith, by linarith, by linarith, ?_⟩
  intro p hp q hq t ht
  refine ⟨GNS.translation R (-point p q t), GNS.translation_vacuum R _, ?_⟩
  intro s hs
  have hsmall : |u*s| < r/2 := by
    rw [abs_mul, abs_of_pos hu]
    exact (mul_le_of_le_one_right hu.le (hf _ hs)).trans_lt hu'
  have he (x y : ℝ) (hy : y ∈ Set.Ioo (x-r/2) (x+r/2)) : |y+u*s-x| < r := by
    rw [abs_lt] at hsmall ⊢
    constructor <;> linarith [hy.1, hy.2]
  rw [op]
  apply hb _ _ _ (he _ _ hp) (he _ _ hq) (he _ _ ht)
  rw [mem_conjugate, StarAlgEquiv.symm_apply_apply]
  exact ha j

theorem localApprox {x y : GNS.space R}
    (h : Fits M V.algebra) (h' : Fits M V.algebra.commutant) (ha : ∀ j, A j ∈ M)
    (hv : Tendsto (fun j => A j (GNS.vacuum R)) atTop (𝓝 x))
    (hw : Tendsto (fun j => star (A j) (GNS.vacuum R)) atTop (𝓝 y)) :
    V.LocalApprox (GNS.Spectrum.timeHeat R) x := by
  let b : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  let f := b.normed volume
  have hf (s : ℝ) (hs : s ∈ tsupport f) : |s| ≤ 1 := by
    rw [show tsupport f = Metric.closedBall 0 b.rOut from b.tsupport_normed_eq,
      Metric.mem_closedBall, Real.dist_eq, sub_zero] at hs
    exact hs
  refine ⟨realFrame R, heatTube R, f, A, Axes.zero R, b.contDiff_normed,
    b.hasCompactSupport_normed, b.integral_normed, hv,
    ⟨‖y‖ + 1, hw.norm.eventually_le_const (lt_add_one ‖y‖)⟩,
    h.uniformBox h' ha hf, ?_⟩
  exact (h'.spacelike ha hf).mono fun _ hu => Eventually.of_forall hu

end UniqueCFT.Diamond.Domain.Fits
end
