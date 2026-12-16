module

public import UniqueCFT.Field.Ordered.WedgeBoundary
import IsingI.Cluster
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! Local polynomial cyclicity in the physical Wightman Hilbert space.
The same one-point cutoff at each insertion gives an open product patch.
The joint distribution on the patch determines all vacuum coefficients. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick.Pair

open Metric QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open scoped ComplexInnerProductSpace

variable {n : ℕ} {E : Euclidean 2} {R : WightmanFamily 2} (h : Pair E R)
  {O : Set (Point 2)} {u : space R}

private def cutoff (n : ℕ) (f : RealTest) : Test 2 n :=
  SchwartzMap.productTensor fun _ => SchwartzMap.postcompCLM Complex.ofRealCLM f

private theorem cutoff_apply (f : RealTest) (x : Config 2 n) :
    cutoff n f x = ((∏ i, f (x i) : ℝ) : ℂ) := by
  rw [cutoff, SchwartzMap.productTensor_apply, Complex.ofReal_prod]
  rfl

private theorem inner_cutoff_zero (f : RealTest)
    (hf : HasCompactSupport (⇑f)) (hs : tsupport (⇑f) ⊆ O)
    (hu : ∀ v : List RealTest, (∀ g ∈ v, HasCompactSupport (⇑g) ∧ tsupport (⇑g) ⊆ O) →
      ⟪u, vector R v⟫ = 0) (φ : Test 2 n) :
    ⟪u, h.joint n (SchwartzMap.smulLeftCLM ℂ (cutoff n f) φ)⟫ = 0 := by
  let L := ((innerSL ℂ u).comp (h.joint n)).comp (SchwartzMap.smulLeftCLM ℂ (cutoff n f))
  change φ ∈ LinearMap.ker L.toLinearMap
  refine (ContinuousLinearMap.isClosed_ker L).closure_subset_iff.mpr ?_
    (IsingI.schwartzTensorDensity n φ)
  apply Submodule.span_le.mpr
  rintro ψ ⟨g, hg⟩
  let w (i : Fin n) : RealTest := SchwartzMap.smulLeftCLM ℝ f (g i)
  have hw (i : Fin n) : tsupport (⇑(w i)) ⊆ tsupport (⇑f) :=
    (SchwartzMap.tsupport_smulLeftCLM_subset _ _).trans Set.inter_subset_right
  have he (x : Config 2 n) :
      SchwartzMap.smulLeftCLM ℂ (cutoff n f) ψ x = ((∏ i, w i (x i) : ℝ) : ℂ) := by
    rw [SchwartzMap.smulLeftCLM_apply_apply (cutoff n f).hasTemperateGrowth,
      cutoff_apply, hg, smul_eq_mul, ← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
    refine congrArg Complex.ofReal (Finset.prod_congr rfl fun i _ => ?_)
    exact (SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth (g i) (x i)).symm
  change ⟪u, h.joint n (SchwartzMap.smulLeftCLM ℂ (cutoff n f) ψ)⟫ = 0
  rw [h.joint_ofFn w _ he]
  apply hu
  intro k hk
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
  exact ⟨hf.isCompact.of_isClosed_subset (isClosed_tsupport _) (hw i), (hw i).trans hs⟩

theorem inner_joint_zero_of_local (ho : IsOpen O) (hn : O.Nonempty)
    (hu : ∀ v : List RealTest, (∀ g ∈ v, HasCompactSupport (⇑g) ∧ tsupport (⇑g) ⊆ O) →
      ⟪u, vector R v⟫ = 0) (φ : Test 2 n) :
    ⟪u, h.joint n φ⟫ = 0 := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let b : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let f : RealTest := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hs : tsupport (⇑f) ⊆ O := by
    change tsupport (⇑b) ⊆ O
    rw [b.tsupport_eq]
    exact hb
  refine h.joint_zero_of_ball u (fun _ => x) (half_pos hr) ?_ φ
  intro ψ hψ
  have he : SchwartzMap.smulLeftCLM ℂ (cutoff n f) ψ = ψ := by
    apply SchwartzMap.ext
    intro y
    rw [SchwartzMap.smulLeftCLM_apply_apply (cutoff n f).hasTemperateGrowth, cutoff_apply]
    by_cases hy : ψ y = 0
    · rw [hy, smul_zero]
    have h1 (i : Fin n) : f (y i) = 1 :=
      b.one_of_mem_closedBall (mem_closedBall.mpr
        ((dist_le_pi_dist y (fun _ => x) i).trans (mem_ball.mp (hψ hy)).le))
    simp [h1]
  have hz := h.inner_cutoff_zero f b.hasCompactSupport hs hu ψ
  rwa [he] at hz

include h in
theorem zero_of_local_orthogonal (ho : IsOpen O) (hn : O.Nonempty)
    (hu : ∀ v : List RealTest, (∀ g ∈ v, HasCompactSupport (⇑g) ∧ tsupport (⇑g) ⊆ O) →
      ⟪u, vector R v⟫ = 0) : u = 0 := by
  have hv (v : List RealTest) : ⟪u, vector R v⟫ = 0 := by
    have he : h.joint _ (tensor v) = vector R v :=
      h.realization.injective ((h.realization_joint _).trans (h.realization_vector v).symm)
    rw [← he]
    exact h.inner_joint_zero_of_local ho hn hu _
  exact inner_self_eq_zero.mp ((Wick.total_words R).induction (P := fun y => ⟪u, y⟫ = 0)
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
    hv (inner_zero_right _)
    (fun _ _ ha hb => by rw [inner_add_right, ha, hb, zero_add])
    (fun _ _ ha => by rw [inner_smul_right, ha, mul_zero]) u)

end UniqueCFT.GNS.Spectrum.Wick.Pair
end
