module

public import UniqueCFT.Conformal.Converse
public import QFTModel.Ising3D.QuantumFieldTheory.Definition.SeparatedKernel

/-! The Ward identity and finite covariance only concern values away from
collisions. Their validity is independent of the representative and of any
constant used to change field units. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter
open scoped ContDiff Topology

variable {Δ : ℝ} {K L : CorrelationKernel} {μ η : FieldLaw}

/-- A constant change of units multiplies the n-point function by cⁿ,
which commutes with the conformal weight. -/
theorem conformal_covariant_rescale (h : IsConformallyCovariant Δ K) (c : ℝ) :
    IsConformallyCovariant Δ (fun n x => c ^ n * K n x) := by
  intro n x hx
  dsimp only
  constructor
  · intro Q v r hQ hr
    rw [(h n x hx).1 Q v r hQ hr, mul_left_comm]
  · intro h0
    rw [(h n x hx).2 h0, mul_left_comm]

/-- Unit inversion is an involution off the pole. -/
theorem unit_inversion_twice {x : Point 2} (hx : x ≠ 0) :
    (radius ((radius x ^ 2)⁻¹ • x) ^ 2)⁻¹ • ((radius x ^ 2)⁻¹ • x) = x := by
  have hp := sqLength_pos hx
  rw [radius_sq, radius_sq, sqLength_smul, smul_smul]
  have he : ((sqLength x)⁻¹ ^ 2 * sqLength x)⁻¹ * (sqLength x)⁻¹ = 1 := by field_simp
  rw [he, one_smul]

/-- Similarity transformations and inversion preserve separated configurations,
so no collision value of either kernel enters the covariance law. -/
theorem conformal_covariant_congr (h : IsConformallyCovariant Δ K)
    (he : ∀ n (x : Config 2 n), Function.Injective x → K n x = L n x) :
    IsConformallyCovariant Δ L := by
  intro n x hx
  constructor
  · intro Q v r hQ hr
    have hi : Function.Injective (fun i => r • Q.mulVec (x i) + v) := by
      intro i j hij
      have hu := smul_right_injective (Point 2) hr.ne' (add_right_cancel hij)
      have hmul := congrArg Q.transpose.mulVec hu
      simp only [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec] at hmul
      exact hx hmul
    rw [← he n _ hi, ← he n x hx]
    exact (h n x hx).1 Q v r hQ hr
  · intro h0
    have hi : Function.Injective (fun i => (radius (x i) ^ 2)⁻¹ • x i) := by
      intro i j hij
      have hu := congrArg (fun y : Point 2 => (radius y ^ 2)⁻¹ • y) hij
      dsimp only at hu
      rw [unit_inversion_twice (h0 i), unit_inversion_twice (h0 j)] at hu
      exact hx hu
    rw [← he n _ hi, ← he n x hx]
    exact (h n x hx).2 h0

/-- The derivative at a separated configuration only uses the kernel on
a neighborhood consisting of separated configurations. -/
theorem WardIdentity.congr (h : WardIdentity Δ K)
    (he : ∀ n (x : Config 2 n), Function.Injective x → K n x = L n x) :
    WardIdentity Δ L := by
  intro n x hx b
  have hne : K n =ᶠ[𝓝 x] L n := Filter.mem_of_superset
    ((isOpen_distinct_config n).mem_nhds hx) (fun y hy => he n y hy)
  rw [← hne.fderiv_eq, ← he n x hx]
  exact h n x hx b

/-- Transferring the differential law through a constant change of units. -/
theorem WardIdentity.rescale (h : WardIdentity Δ K)
    (hs : ∀ n, ContDiffOn ℝ ∞ (K n) {x | Function.Injective x}) (c : ℝ) :
    WardIdentity Δ (fun n x => c ^ n * K n x) := by
  intro n x hx b
  have hd : DifferentiableAt ℝ (K n) x :=
    ((hs n).differentiableOn (by simp) x hx).differentiableAt
      ((isOpen_distinct_config n).mem_nhds hx)
  dsimp only
  rw [fderiv_const_mul hd, smul_apply, smul_eq_mul,
    mul_left_comm (2 * Δ * ∑ i, b ⬝ᵥ x i) (c ^ n), ← mul_add, h n x hx b, mul_zero]

/-- A conformal law has the asserted covariance for every smooth
representative of its separated moments. -/
theorem conformal_of_field (h : IsConformalField μ Δ) (hK : RepresentsSeparatedMoments μ K) :
    IsConformallyCovariant Δ K := by
  obtain ⟨_, L, hL, hc⟩ := h
  exact conformal_covariant_congr hc fun _ _ hx => hK.eq_on_distinct hL hx

/-- A representative may be chosen independently of the construction of
the conformal field. -/
theorem ward_of_field (h : IsConformalField μ Δ) (hK : RepresentsSeparatedMoments μ K) :
    WardIdentity Δ K := by
  have hc := conformal_of_field h hK
  obtain ⟨_, _, hk⟩ := hK
  exact ward_of_conformal hc fun n => (hk n).1

/-- Transfer covariance to an arbitrary representative of a rescaled law. -/
theorem conformal_of_rescaled_kernel (h : IsConformallyCovariant Δ K)
    (hK : RepresentsSeparatedMoments μ K) (hL : RepresentsSeparatedMoments η L)
    (c : ℝ) (he : η = μ.map (fun φ => c • φ)) : IsConformallyCovariant Δ L :=
  conformal_covariant_congr (conformal_covariant_rescale h c)
    fun _ _ hx => (hK.eq_of_rescale hL c he hx).symm

/-- Transfer the Ward identity to an arbitrary representative of a rescaled law. -/
theorem ward_of_rescaled_kernel (h : WardIdentity Δ K)
    (hK : RepresentsSeparatedMoments μ K) (hL : RepresentsSeparatedMoments η L)
    (c : ℝ) (he : η = μ.map (fun φ => c • φ)) : WardIdentity Δ L := by
  have hs : ∀ n, ContDiffOn ℝ ∞ (K n) {x | Function.Injective x} := by
    obtain ⟨_, _, hk⟩ := hK
    exact fun n => (hk n).1
  exact (h.rescale hs c).congr fun _ _ hx => (hK.eq_of_rescale hL c he hx).symm

end UniqueCFT
end
