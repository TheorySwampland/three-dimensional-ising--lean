module

public import UniqueCFT.Conformal.ConverseGeometry
public import UniqueCFT.Conformal.Inversion
public import UniqueCFT.Conformal.Ward

/-! Characterization of scalar conformal covariance by similarities and
the infinitesimal Ward identity for a smooth separated kernel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory Filter
open scoped Topology ContDiff

variable {Δ : ℝ} {K : CorrelationKernel}

/-- Differentiate the finite special conformal law at zero. The domain
condition holds on a single neighborhood for all insertions by finiteness. -/
theorem ward_of_inversion {n : ℕ}
    (hsim : SimilarityCovariant Δ K) (hinv : InversionAt Δ K n)
    (hs : ContDiffOn ℝ ∞ (K n) {x | Function.Injective x})
    (x : Config 2 n) (hx : Function.Injective x) (b : Point 2) :
    fderiv ℝ (K n) x (fun i => wardVector b (x i)) +
      (2 * Δ * ∑ i, b ⬝ᵥ x i) * K n x = 0 := by
  have hd0 (p : Point 2) : specialDenom ((0 : ℝ) • b) p = 1 := by
    simp [specialDenom, sqLength]
  have hm0 (p : Point 2) : specialMap ((0 : ℝ) • b) p = p := by
    rw [specialMap, hd0, inv_one, one_smul, zero_smul, smul_zero, sub_zero]
  have hp (i) : 0 < specialDenom ((0 : ℝ) • b) (x i) := by rw [hd0]; exact one_pos
  have hp' : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < specialDenom (t • b) (x i) :=
    eventually_all.mpr fun i =>
      (hasDerivAt_specialDenom (hp i)).continuousAt.eventually (lt_mem_nhds (hp i))
  let y := fun t : ℝ => fun i => specialMap (t • b) (x i)
  have hpath : HasDerivAt y (fun i => wardVector b (x i)) 0 := by
    refine hasDerivAt_pi.mpr fun i => ?_
    simpa only [hm0] using hasDerivAt_specialMap (hp i)
  have hk : DifferentiableAt ℝ (K n) x :=
    (hs.differentiableOn (by simp) x hx).differentiableAt
      ((isOpen_distinct_config n).mem_nhds hx)
  have hy0 : y 0 = x := funext fun _ => hm0 _
  have hder : HasDerivAt (fun t => K n (y t))
      (fderiv ℝ (K n) x (fun i => wardVector b (x i))) 0 :=
    (show HasFDerivAt (K n) (fderiv ℝ (K n) x) (y 0) by
      rw [hy0]; exact hk.hasFDerivAt).comp_hasDerivAt 0 hpath
  have hw := (hasDerivAt_specialWeight_prod (-Δ) hp).mul_const (K n x)
  simp only [neg_neg, hd0, hm0, Real.one_rpow, Finset.prod_const_one, mul_one] at hw
  have hfun : (fun t => K n (y t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => (∏ i, specialDenom (t • b) (x i) ^ Δ) * K n x) :=
    hp'.mono fun _ ht => special_covariant_at_of_inversion hsim hinv hx ht
  rw [hder.unique (hw.congr_of_eventuallyEq hfun)]
  ring

/-- Recover the scalar Ward identity from finite conformal covariance. -/
theorem ward_of_conformal (h : IsConformallyCovariant Δ K)
    (hs : ∀ n, ContDiffOn ℝ ∞ (K n) {x | Function.Injective x}) : WardIdentity Δ K :=
  fun n => ward_of_inversion (fun m x hx => (h m x hx).1)
    (fun x hx => (h n x hx).2) (hs n)

/-- Equivalence on the entire separated region, including configurations
with a point at the origin. -/
theorem conformal_iff_similarity_and_ward
    (hs : ∀ n, ContDiffOn ℝ ∞ (K n) {x | Function.Injective x}) :
    IsConformallyCovariant Δ K ↔ SimilarityCovariant Δ K ∧ WardIdentity Δ K :=
  ⟨fun h => ⟨fun n x hx => (h n x hx).1, ward_of_conformal h hs⟩,
    fun h => conformal_of_special h.1 (h.2.special_covariant hs)⟩

end UniqueCFT
end
