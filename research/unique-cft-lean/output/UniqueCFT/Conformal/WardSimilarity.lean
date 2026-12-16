module

public import UniqueCFT.Conformal.WardRotation

/-! Infinitesimal translations and dilations of homogeneous correlation
kernels. All derivatives refer to the open set of distinct insertions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory Filter
open scoped ContDiff Topology

variable {Δ : ℝ} {K : CorrelationKernel} {n : ℕ}

/-- A simultaneous translation and positive dilation of all insertions. -/
def positiveSimilarity (r : ℝ) (u : Point 2) (x : Config 2 n) : Config 2 n :=
  fun i => r • x i + u

theorem positiveSimilarity_injective {r : ℝ} (hr : 0 < r) (u : Point 2)
    {x : Config 2 n} (hx : Function.Injective x) :
    Function.Injective (positiveSimilarity r u x) := by
  intro i j he
  exact hx (smul_right_injective _ hr.ne' (add_right_cancel he))

/-- Specialization to similarities whose orthogonal part is the identity. -/
theorem SimilarityCovariant.positive_similarity (hsim : SimilarityCovariant Δ K)
    {r : ℝ} (hr : 0 < r) (u : Point 2) {x : Config 2 n} (hx : Function.Injective x) :
    K n (positiveSimilarity r u x) = r ^ (-(n : ℝ) * Δ) * K n x := by
  unfold positiveSimilarity
  simpa only [Matrix.one_mulVec] using hsim n x hx 1 u r (by simp) hr

/-- The joint differential vanishes on constant displacements. -/
theorem SimilarityCovariant.fderiv_translation (hsim : SimilarityCovariant Δ K)
    (hs : ContDiffOn ℝ ∞ (K n) {x | Function.Injective x})
    {x : Config 2 n} (hx : Function.Injective x) (u : Point 2) :
    fderiv ℝ (K n) x (fun _ => u) = 0 := by
  apply (hasDerivAt_separated_line hx (fun _ => u) hs).unique
  apply (hasDerivAt_const (0 : ℝ) (K n x)).congr_of_eventuallyEq
  refine Eventually.of_forall fun t => ?_
  have h := hsim.positive_similarity zero_lt_one (t • u) hx
  unfold positiveSimilarity at h
  simp only [one_smul, Real.one_rpow, one_mul] at h
  exact h

/-- Euler's homogeneous-function identity for the separated kernel. -/
theorem SimilarityCovariant.fderiv_euler (hsim : SimilarityCovariant Δ K)
    (hs : ContDiffOn ℝ ∞ (K n) {x | Function.Injective x})
    {x : Config 2 n} (hx : Function.Injective x) :
    fderiv ℝ (K n) x x = (-(n : ℝ) * Δ) * K n x := by
  apply (hasDerivAt_separated_line hx x hs).unique
  have hd : HasDerivAt (fun t : ℝ => 1 + t) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add 1
  have hp : 0 < 1 + (0 : ℝ) := by simp
  have he : HasDerivAt (fun t : ℝ => (1 + t) ^ (-(n : ℝ) * Δ) * K n x)
      ((-(n : ℝ) * Δ) * K n x) 0 := by
    apply ((hd.rpow_const (p := -(n : ℝ) * Δ) (Or.inl hp.ne')).mul_const (K n x)).congr_deriv
    simp
  apply he.congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hp)] with t ht
  have h := hsim.positive_similarity (r := 1 + t) ht 0 hx
  unfold positiveSimilarity at h
  simp only [add_smul, one_smul, add_zero] at h
  exact h

/-- Push the displacement forward with the same similarity as the base
configuration. The derivative then has the original homogeneity. -/
theorem SimilarityCovariant.fderiv_positive_similarity (hsim : SimilarityCovariant Δ K)
    (hs : ContDiffOn ℝ ∞ (K n) {x | Function.Injective x})
    {x : Config 2 n} (hx : Function.Injective x) {r : ℝ} (hr : 0 < r) (u : Point 2)
    (v : Config 2 n) :
    fderiv ℝ (K n) (positiveSimilarity r u x) (r • v) =
      r ^ (-(n : ℝ) * Δ) * fderiv ℝ (K n) x v := by
  apply (hasDerivAt_separated_line (positiveSimilarity_injective hr u hx) (r • v) hs).unique
  apply ((hasDerivAt_separated_line hx v hs).const_mul (r ^ (-(n : ℝ) * Δ))).congr_of_eventuallyEq
  have hline : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    have hl : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa using hl.tendsto 0
  filter_upwards [hline ((isOpen_distinct_config n).mem_nhds hx)] with t ht
  have he : positiveSimilarity r u x + t • r • v = positiveSimilarity r u (x + t • v) := by
    funext i
    simp only [Pi.smul_apply, Pi.add_apply, positiveSimilarity, smul_add, smul_smul]
    rw [mul_comm t r, add_right_comm]
  rw [he]
  exact hsim.positive_similarity hr u ht

end UniqueCFT
end
