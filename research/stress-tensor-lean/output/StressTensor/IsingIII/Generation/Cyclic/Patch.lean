module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Joint
import OSReconstruction.Wightman.Reconstruction.WickRotation.RToEForwardTube
import IsingI.Cluster
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! A spectral distribution is determined by products of tests in any
one nonempty open set. This argument fixes the number and labels of the
insertions before applying uniqueness in the forward tube. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Cyclic

open OSReconstruction Filter Metric QFTInfra.Foundation QFTModel.Ising3D
open StressTensor.IsingIII.OPE.Buffered.Tube (test Momentum)
open scoped Topology

variable {n : ℕ} {O : Set (Point 2)}

/-- Local uniqueness in the original, unflattened spacetime coordinates. -/
theorem zero_of_ball (V : Test 2 n →L[ℂ] ℂ)
    (hs : HasFourierSupportInDualCone (ForwardConeFlat 2 n) (V.comp (test n)))
    (x : Config 2 n) {r : ℝ} (hr : 0 < r)
    (hz : ∀ φ : Test 2 n, Function.support (⇑φ) ⊆ ball x r → V φ = 0)
    (φ : Test 2 n) : V φ = 0 := by
  let e := flattenCLEquivReal n (2+1)
  have hn : ∀ᶠ y in 𝓝 (e x), e.symm y ∈ ball x r := by
    refine e.symm.continuous.continuousAt.eventually ?_
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact ball_mem_nhds _ hr
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp hn
  have hc : IsCone (ForwardConeFlat 2 n) :=
    fun y hy t ht => forwardConeFlat_isCone 2 n t ht y hy
  have ht := UniqueCFT.GNS.spectral_local_zero (forwardConeFlat_isOpen 2 n)
    (forwardConeFlat_convex 2 n) hc (rToEForwardConeFlat_salient n)
    (forwardConeFlat_nonempty 2 n) _ hs (e x) hδ
  have htest (f : SchwartzMap (Momentum n) ℂ) :
      V.comp (test n) (physicsFourierFlatCLM f) =
        V (OSReconstruction.unflattenSchwartzNPoint (d := 2) f) := by
    rw [ContinuousLinearMap.comp_apply, test, ContinuousLinearMap.comp_apply,
      physicsFourierFlatInvCLM_left]
  have hlocal (f : SchwartzMap (Momentum n) ℂ) (_ : HasCompactSupport ⇑f)
      (hf : tsupport ⇑f ⊆ ball (e x) δ) : V.comp (test n) (physicsFourierFlatCLM f) = 0 := by
    rw [htest]
    apply hz
    intro y hy
    have hi : e y ∈ ball (e x) δ := hf (subset_tsupport _ hy)
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hb (mem_ball.mp hi)
  have he : OSReconstruction.unflattenSchwartzNPoint (d := 2)
      (OSReconstruction.flattenSchwartzNPoint (d := 2) φ) = φ := by
    apply SchwartzMap.ext
    intro y
    change φ (e.symm (e y)) = φ y
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have h := ht hlocal (OSReconstruction.flattenSchwartzNPoint (d := 2) φ)
  rwa [htest, he] at h

private def cutoff (n : ℕ) (f : RealTest) : Test 2 n :=
  SchwartzMap.productTensor fun _ => SchwartzMap.postcompCLM Complex.ofRealCLM f

private theorem cutoff_apply (f : RealTest) (x : Config 2 n) :
    cutoff n f x = ((∏ i, f (x i) : ℝ) : ℂ) := by
  rw [cutoff, SchwartzMap.productTensor_apply, Complex.ofReal_prod]
  rfl

/-- The local hypothesis involves products only. Density after multiplying
by a fixed cutoff supplies the entire ball of boundary tests. -/
theorem zero_of_products (V : Test 2 n →L[ℂ] ℂ)
    (hs : HasFourierSupportInDualCone (ForwardConeFlat 2 n) (V.comp (test n)))
    (ho : IsOpen O) (hn : O.Nonempty)
    (hz : ∀ g : Fin n → RealTest, (∀ i, HasCompactSupport ⇑(g i) ∧ tsupport ⇑(g i) ⊆ O) →
      ∀ F : Test 2 n, (∀ x, F x = ((∏ i, g i (x i) : ℝ) : ℂ)) → V F = 0)
    (φ : Test 2 n) : V φ = 0 := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let b : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let f : RealTest := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hO : tsupport ⇑f ⊆ O := by
    change tsupport (⇑b) ⊆ O
    rw [b.tsupport_eq]
    exact hb
  let L := V.comp (SchwartzMap.smulLeftCLM ℂ (cutoff n f))
  have hL (ψ : Test 2 n) : L ψ = 0 := by
    change ψ ∈ LinearMap.ker L.toLinearMap
    refine (ContinuousLinearMap.isClosed_ker L).closure_subset_iff.mpr ?_
      (IsingI.schwartzTensorDensity n ψ)
    apply Submodule.span_le.mpr
    rintro F ⟨g, hg⟩
    let w (i : Fin n) : RealTest := SchwartzMap.smulLeftCLM ℝ f (g i)
    have hw (i : Fin n) : tsupport ⇑(w i) ⊆ tsupport ⇑f :=
      (SchwartzMap.tsupport_smulLeftCLM_subset _ _).trans Set.inter_subset_right
    change V (SchwartzMap.smulLeftCLM ℂ (cutoff n f) F) = 0
    apply hz w
    · intro i
      exact ⟨b.hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _) (hw i),
        (hw i).trans hO⟩
    intro y
    rw [SchwartzMap.smulLeftCLM_apply_apply (cutoff n f).hasTemperateGrowth, cutoff_apply,
      hg, smul_eq_mul, ← Complex.ofReal_mul, ← Finset.prod_mul_distrib]
    refine congrArg Complex.ofReal (Finset.prod_congr rfl fun i _ => ?_)
    exact (SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth (g i) (y i)).symm
  refine zero_of_ball V hs (fun _ => x) (half_pos hr) ?_ φ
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
  rw [← he]
  exact hL ψ

end StressTensor.IsingIII.Generation.Cyclic
end
