module

public import UniqueCFT.Model.Loop.ChannelJump
import Mathlib.Analysis.Normed.MulAction

/-! Small simultaneous dilations can turn a weakly nested family
into a strictly buffered one. The exceptional set for exact duality
is then still countable in the original family. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Pulse Entropy.Sweep Geometry.Wedge Spectrum Set Metric Narrow Bornology
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {ξ : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p ξ μ)
    (hR : IsWightmanReconstruction μ R) {U : ℝ → Set ℂ} {A : Set ℂ} {f : ℝ → ℝ} {l r Δ k : ℝ}

theorem scale_curve (hk : 0 < k) (hc : CurveCover (frontier A)) :
    CurveCover (frontier ((fun z => k⁻¹ • z) ⁻¹' A)) := by
  have h : Continuous (fun z : ℂ => k⁻¹ • z) := by fun_prop
  obtain ⟨γ,a,b,hab,hγ,hs⟩ := hc
  refine ⟨(k • ·) ∘ γ,a,b,hab,
    (lipschitzWith_smul k).lipschitzOnWith.comp_boundedVariationOn (mapsTo_univ γ _) hγ,?_⟩
  intro z hz
  obtain ⟨x,hx,he⟩ := hs (h.frontier_preimage_subset A hz)
  exact ⟨x,hx,by rw [Function.comp_apply,he,smul_inv_smul₀ hk.ne']⟩

theorem exact_from_scale (hs : IsScaleCovariant μ Δ) (hk : 0 < k) (ho : IsOpen A)
    (he : Curve.Exact (planeNet (completedGround hμ hR).net) ((fun z => k⁻¹ • z) ⁻¹' A)) :
    Curve.Exact (planeNet (completedGround hμ hR).net) A := by
  let u := contraction hR hs 0 k⁻¹
  let M := planeNet (completedGround hμ hR).net
  have hm (B : Set ℂ) (hb : IsOpen B) :
      conjugate u (M ((fun z => k⁻¹ • z) ⁻¹' B)) = M B := by
    simpa only [smul_zero,sub_zero] using
      contraction_on_open hμ hR hs (0:ℂ) (inv_pos.mpr hk) hb
  have hcl : closure ((fun z => k⁻¹ • z) ⁻¹' A) = (fun z => k⁻¹ • z) ⁻¹' closure A :=
    ((Homeomorph.smulOfNeZero k⁻¹ (inv_ne_zero hk.ne')).preimage_closure A).symm
  have hh := conjugate_mono u he
  rw [← conjugate_commutant,hcl,← preimage_compl,hm _ isClosed_closure.isOpen_compl,
    hm A ho] at hh
  exact hh

theorem countable_exact_scaled (hs : IsScaleCovariant μ Δ) (hlr : l < r)
    (hf : ∀ t ∈ Icc l r, 0 < f t)
    (ho : ∀ t ∈ Icc l r, IsOpen (U t))
    (hb : ∀ t ∈ Icc l r, IsBounded (U t))
    (hc : ∀ t ∈ Icc l r, CurveCover (frontier (U t)))
    (hm : ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, s < t →
      ∀ z ∈ closure (U s), (f s / f t) • z ∈ U t) :
    {s ∈ Ioo l r | ¬ Curve.Exact (planeNet (completedGround hμ hR).net) (U s)}.Countable := by
  let V (t : ℝ) := (fun z => (f t)⁻¹ • z) ⁻¹' U t
  have hV : ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, s < t → closure (V s) ⊆ V t := by
    intro s hs' t ht hst z hz
    have hu : (f s)⁻¹ • z ∈ closure (U s) :=
      (show Continuous (fun z : ℂ => (f s)⁻¹ • z) by fun_prop).closure_preimage_subset _ hz
    have hx := hm s hs' t ht hst _ hu
    rwa [div_eq_inv_mul,mul_smul,smul_inv_smul₀ (hf _ hs').ne'] at hx
  have hh := countable_exact hμ hR hlr
    (fun t ht => (ho t ht).preimage (show Continuous (fun z : ℂ => (f t)⁻¹ • z) by fun_prop))
    (fun _ ht => Curve.bounded_scale (inv_pos.mpr (hf _ ht)) (hb _ ht))
    (fun _ ht => scale_curve (hf _ ht) (hc _ ht)) hV
  apply hh.mono
  rintro t ⟨ht,hn⟩
  exact ⟨ht,fun he => hn (exact_from_scale hμ hR hs (hf t (Ioo_subset_Icc_self ht))
    (ho t (Ioo_subset_Icc_self ht)) he)⟩

end UniqueCFT.GNS
end
