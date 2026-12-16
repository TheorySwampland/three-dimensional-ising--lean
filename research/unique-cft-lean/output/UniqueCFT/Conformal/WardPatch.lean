module

public import UniqueCFT.Conformal.WardSimilarity

/-! Localization of the time Ward identity. A simultaneous positive dilation
and time translation places a finite ordered tuple in any fixed neighborhood
of the unit time vector. The translation and Euler equations cancel the
lower-order terms of the transformed Ward operator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory Filter
open scoped Topology ContDiff

variable {n : ℕ} {Δ : ℝ} {K : CorrelationKernel}

/-- The time component of the infinitesimal conformal equation at one tuple. -/
def timeWardResidual (Δ : ℝ) (K : CorrelationKernel) (x : Config 2 n) : ℝ :=
  fderiv ℝ (K n) x (fun i => wardVector (Pi.single 0 1) (x i)) +
    (2 * Δ * ∑ i, x i 0) * K n x

private theorem wardVector_time_translate (x : Point 2) (r : ℝ) :
    wardVector (Pi.single 0 1) (r • x + Pi.single 0 1) =
      r ^ 2 • wardVector (Pi.single 0 1) x + (2 * r) • x + Pi.single 0 1 := by
  funext i
  simp only [wardVector, sqLength, add_dotProduct, dotProduct_add, single_dotProduct,
    dotProduct_single, Pi.single_eq_same, smul_dotProduct, dotProduct_smul, Pi.smul_apply,
    Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- The Ward residual has degree one more than the kernel. This identity
requires no infinitesimal conformal assumption. -/
theorem SimilarityCovariant.residual_motion (hsim : SimilarityCovariant Δ K)
    (hs : ContDiffOn ℝ ∞ (K n) {x | Function.Injective x})
    {x : Config 2 n} (hx : Function.Injective x) {r : ℝ} (hr : 0 < r) :
    r * timeWardResidual Δ K (positiveSimilarity r (Pi.single 0 1) x) =
      r ^ (-(n : ℝ) * Δ) * r ^ 2 * timeWardResidual Δ K x := by
  let e : Point 2 := Pi.single 0 1
  let y := positiveSimilarity r e x
  let V (z : Config 2 n) := fun i => wardVector e (z i)
  have hv : V y = r ^ 2 • V x + (2 * r) • x + (fun _ => e) := by
    funext i
    exact wardVector_time_translate (x i) r
  have hv' := hsim.fderiv_positive_similarity hs hx hr e (V y)
  rw [map_smul, smul_eq_mul] at hv'
  have hxv : fderiv ℝ (K n) x (V y) = r ^ 2 * fderiv ℝ (K n) x (V x) +
      2 * r * ((-(n : ℝ) * Δ) * K n x) := by
    rw [hv, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      hsim.fderiv_euler hs hx, hsim.fderiv_translation hs hx e, add_zero]
  have htime : ∑ i, y i 0 = r * (∑ i, x i 0) + n := by
    simp only [y, positiveSimilarity, e, Pi.add_apply, Pi.single_eq_same, Pi.smul_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  change r * (fderiv ℝ (K n) y (V y) + (2 * Δ * ∑ i, y i 0) * K n y) =
    r ^ (-(n : ℝ) * Δ) * r ^ 2 *
      (fderiv ℝ (K n) x (V x) + (2 * Δ * ∑ i, x i 0) * K n x)
  rw [mul_add, htime, hv', hxv, hsim.positive_similarity hr e hx]
  ring

/-- The identity on one space-time patch determines its value at every
ordered configuration of this arity. -/
theorem time_ward_of_patch
    (hs : ContDiffOn ℝ ∞ (K n) {x | Function.Injective x}) (hsim : SimilarityCovariant Δ K)
    {U : Set (Point 2)} (hU : U ∈ 𝓝 (Pi.single 0 1 : Point 2))
    (hw : ∀ y : Config 2 n, StrictMono (fun i => y i 0) →
      (∀ i, y i ∈ U) → timeWardResidual Δ K y = 0)
    (x : Config 2 n) (hx : StrictMono (fun i => x i 0)) :
    timeWardResidual Δ K x = 0 := by
  let e : Point 2 := Pi.single 0 1
  have hy : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, r • x i + e ∈ U := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun r : ℝ => r • x i + e) := by fun_prop
    have ht : Tendsto (fun r : ℝ => r • x i + e) (𝓝[>] 0) (𝓝 e) := by
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    exact ht hU
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hyr⟩ := (hpos.and hy).exists
  have hmono : StrictMono (fun i => positiveSimilarity r e x i 0) := by
    intro i j hij
    exact add_lt_add_left (mul_lt_mul_of_pos_left (hx hij) hr) _
  have hi : Function.Injective x := fun _ _ he => hx.injective (congrFun he 0)
  have h := hsim.residual_motion hs hi hr
  rw [hw _ hmono hyr, mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left
    (mul_pos (Real.rpow_pos_of_pos hr _) (pow_pos hr _)).ne'

/-- It suffices to prove the ordered Ward equation entirely in the positive
time half-space. -/
theorem time_ward_of_positive
    (hs : ContDiffOn ℝ ∞ (K n) {x | Function.Injective x}) (hsim : SimilarityCovariant Δ K)
    (hw : ∀ y : Config 2 n, StrictMono (fun i => y i 0) →
      (∀ i, 0 < y i 0) → timeWardResidual Δ K y = 0)
    (x : Config 2 n) (hx : StrictMono (fun i => x i 0)) :
    timeWardResidual Δ K x = 0 := by
  have hU : {y : Point 2 | 0 < y 0} ∈ 𝓝 (Pi.single 0 1 : Point 2) :=
    (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds (by simp)
  exact time_ward_of_patch hs hsim hU hw x hx

end UniqueCFT
end
