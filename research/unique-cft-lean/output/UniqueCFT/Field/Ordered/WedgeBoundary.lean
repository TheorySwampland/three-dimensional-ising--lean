module

public import UniqueCFT.Field.Ordered.WedgeSpectrum
public import UniqueCFT.Field.Ordered.WedgeUniqueness
import OSReconstruction.Wightman.Reconstruction.WickRotation.RToEForwardTube

/-! A joint vacuum distribution tested against any Hilbert vector
has the full forward spectral support. Its values on a single open
product patch therefore determine it globally. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick.Pair

open OSReconstruction Filter MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom
open Metric
open scoped ComplexInnerProductSpace Topology

variable {n : ℕ} {E : Euclidean 2} {R : WightmanFamily 2} (h : Pair E R)

/-- The spectral distribution of the vacuum-to-vector pairing, with
the canonical physics Fourier normalization. -/
def jointFrequency (n : ℕ) (u : space R) :
    SchwartzMap (Fin (n * (2 + 1)) → ℝ) ℂ →L[ℂ] ℂ :=
  ((innerSL ℂ u).comp (h.joint n)).comp
    ((_root_.unflattenSchwartzNPoint (d := 2)).comp physicsFourierFlatInvCLM)

theorem jointFrequency_apply (u : space R) (φ : SchwartzMap (Fin (n * (2 + 1)) → ℝ) ℂ) :
    h.jointFrequency n u (physicsFourierFlatCLM φ) =
      ⟪u, h.joint n (_root_.unflattenSchwartzNPoint (d := 2) φ)⟫ := by
  rw [jointFrequency, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, physicsFourierFlatInvCLM_left]
  rfl

theorem jointFrequency_support (n : ℕ) (u : space R) :
    HasFourierSupportInDualCone (ForwardConeFlat 2 n) (h.jointFrequency n u) := by
  intro φ hφ
  obtain ⟨ψ, rfl⟩ := physicsFourierFlatCLM_surjective (n * (2 + 1)) φ
  rw [h.jointFrequency_apply]
  have hz : h.joint n (_root_.unflattenSchwartzNPoint (d := 2) ψ) = 0 := by
    apply h.joint_flat_spectrum
    intro p hp
    have he : _root_.flattenSchwartzNPoint (d := 2)
        (_root_.unflattenSchwartzNPoint (d := 2) ψ) = ψ := by
      apply SchwartzMap.ext
      intro x
      rw [_root_.flattenSchwartzNPoint_apply, _root_.unflattenSchwartzNPoint_apply,
        ContinuousLinearEquiv.apply_symm_apply]
    rw [he]
    by_contra hn
    exact hφ p hn (dual_of_tailMomentum hp)
  rw [hz, inner_zero_right]

/-- A compact open patch of zero matrix elements forces the same
matrix element to vanish on every test, without support conditions. -/
theorem joint_zero_of_ball (u : space R) (x : Config 2 n) {r : ℝ} (hr : 0 < r)
    (hz : ∀ φ : Test 2 n, Function.support (⇑φ) ⊆ ball x r → ⟪u, h.joint n φ⟫ = 0)
    (φ : Test 2 n) : ⟪u, h.joint n φ⟫ = 0 := by
  let e := flattenCLEquivReal n (2 + 1)
  have hne : ∀ᶠ y in 𝓝 (e x), e.symm y ∈ ball x r := by
    refine e.symm.continuous.continuousAt.eventually ?_
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact ball_mem_nhds _ hr
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp hne
  have hc : IsCone (ForwardConeFlat 2 n) := fun y hy t ht => forwardConeFlat_isCone 2 n t ht y hy
  have he : _root_.unflattenSchwartzNPoint (d := 2)
      (_root_.flattenSchwartzNPoint (d := 2) φ) = φ := by
    apply SchwartzMap.ext
    intro z
    rw [_root_.unflattenSchwartzNPoint_apply, _root_.flattenSchwartzNPoint_apply,
      ContinuousLinearEquiv.symm_apply_apply]
  have ht := spectral_local_zero (forwardConeFlat_isOpen 2 n) (forwardConeFlat_convex 2 n)
    hc (rToEForwardConeFlat_salient n) (forwardConeFlat_nonempty 2 n) _
    (h.jointFrequency_support n u) (e x) hδ
  have hh (ψ : SchwartzMap (Fin (n * (2 + 1)) → ℝ) ℂ)
      (_ : HasCompactSupport (⇑ψ)) (hs : tsupport (⇑ψ) ⊆ ball (e x) δ) :
      h.jointFrequency n u (physicsFourierFlatCLM ψ) = 0 := by
    rw [h.jointFrequency_apply]
    apply hz
    intro y hy
    have hi : e y ∈ ball (e x) δ := hs (subset_tsupport _ hy)
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hb (mem_ball.mp hi)
  have hfinal := ht hh (_root_.flattenSchwartzNPoint (d := 2) φ)
  rwa [h.jointFrequency_apply, he] at hfinal

end UniqueCFT.GNS.Spectrum.Wick.Pair
end
