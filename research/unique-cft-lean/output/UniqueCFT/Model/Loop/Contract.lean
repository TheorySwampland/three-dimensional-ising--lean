module

public import UniqueCFT.Model.Loop.Dual
public import UniqueCFT.Geometry.Pulse.PlaneShift
public import UniqueCFT.Conformal.Modular.Table.Translation

/-! Exact duality of bounded windows admitting an inward contraction.
Thick duality first locates the exterior commutant inside each slightly
expanded window. A strongly continuous family of physical movements
then removes the expansion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Pulse Entropy.Planar GNS.Spectrum
open Geometry.Wedge Geometry.Pulse Filter Set
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α r Δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {A B : Set ℂ} {c : ℂ}

namespace GNS

variable (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ)

theorem completed_buffer (hb : Bornology.IsBounded B) (ho : IsOpen A)
    (hn : A.Nonempty) (hi : closure B ⊆ A) :
    (planeNet (completedGround hμ hR).net (closure B)ᶜ).commutant ≤
      planeNet (completedGround hμ hR).net A := by
  let D := canonical (ν := ν) hμ
  obtain ⟨u,hu,hk⟩ := Patch.covers_compact ho hn hi hb.isCompact_closure
  rw [reconstructed_plane hμ hR,physicalPlane_eq hμ hR D,Function.comp_apply,Function.comp_apply,
    D.openNet_eq isClosed_closure.isOpen_compl,D.openNet_eq ho,represent_commutant]
  exact represent_mono _ ((D.dual (ν := ν) hμ u hk).trans (D.system.stage_le (i := u) hu))

def contraction (c : ℂ) (r : ℝ) : Motion (space R) :=
  Modular.Table.translation (Diamond.wedgeTranslation R) (plane (-((r-1) • c))) *
    Diamond.dilationUnitary hR hs r

theorem contraction_limit (c : ℂ) : ToIdentity (contraction hR hs c) (𝓝[<] 1) := by
  have ht : Tendsto (fun r : ℝ => plane (-((r-1) • c))) (𝓝[<] 1) (𝓝 0) := by
    have he : Continuous (fun r : ℝ => plane (-((r-1) • c))) := by fun_prop
    exact (he.tendsto' 1 0 (by simp [plane])).mono_left nhdsWithin_le_nhds
  have hu : ToIdentity (fun r : ℝ =>
      Modular.Table.translation (Diamond.wedgeTranslation R) (plane (-((r-1) • c))))
      (𝓝[<] 1) := fun x => (Diamond.wedgeTranslation R).tendsto_op ht x
  apply hu.mul
  intro x
  have hl : Tendsto Real.log (𝓝[<] 1) (𝓝 0) := by
    rw [← Real.log_one]
    exact (Real.continuousAt_log one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds
  have hh := (((Diamond.scaleGroup hR hs).continuous x).tendsto 0).comp hl
  rw [(Diamond.scaleGroup hR hs).zero] at hh
  exact hh

theorem contraction_on_open (c : ℂ) (hr : 0 < r) (ho : IsOpen B) :
    conjugate (contraction hR hs c r) (planeNet (completedGround hμ hR).net
      ((fun z => r • z - (r-1) • c) ⁻¹' B)) = planeNet (completedGround hμ hR).net B := by
  let d := -((r-1) • c)
  let V := (fun z => z + d) ⁻¹' B
  have he : ((fun z => r • z - (r-1) • c) ⁻¹' B) = (fun z => r • z) ⁻¹' V := by
    ext
    simp only [mem_preimage,V,d,sub_eq_add_neg]
  have hu : IsOpen ((fun z => r • z) ⁻¹' V) :=
    (ho.preimage (continuous_id.add continuous_const)).preimage (by fun_prop)
  have hl : Edge.Relabel R (Diamond.dilationUnitary hR hs r) (Edge.scaleLetter Δ (Real.log r)) :=
    Diamond.scaleGroup_vector hR hs _
  have hh := Completion.scale _ hl hμ hR (develop ((fun z => r • z) ⁻¹' V))
  rw [Real.exp_log hr, develop_image_preimage hr.ne'] at hh
  rw [he, planeNet_open _ hu, planeNet_open _ ho, contraction, conjugate_mul, hh,
    Modular.Table.translate_eq (completed_covariant hμ hR)]
  change (completedGround hμ hR).net.alg ((fun p => p + plane d) '' develop V) = _
  rw [show develop V = shifted (plane d) (develop B) from (shifted_develop d B).symm]
  exact congrArg _ (image_preimage_eq _ (fun p => ⟨p - plane d,sub_add_cancel _ _⟩))

include hs in
theorem exact_inset (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hn : B.Nonempty) (hi : Curve.Inset B c) :
    Curve.Exact (planeNet (completedGround hμ hR).net) B := by
  apply (contraction_limit hR hs c).closed
  filter_upwards [hi,(eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds] with s ht hp
  have hv : IsOpen ((fun z : ℂ => s • z - (s-1) • c) ⁻¹' B) := ho.preimage (by fun_prop)
  have he := completed_buffer hμ hR hb hv (hn.mono (subset_closure.trans ht)) ht
  exact (conjugate_mono _ he).trans_eq (contraction_on_open hμ hR hs c hp ho)

end GNS

theorem FixedArmLimit.exact_inset (h : FixedArmLimit hμ hR α t) (ho : IsOpen B)
    (hb : Bornology.IsBounded B) (hn : B.Nonempty) (hi : Curve.Inset B c) :
    Curve.Exact (planeNet (completedGround hμ hR).net) B := by
  obtain ⟨_,hs⟩ := h.scale
  exact GNS.exact_inset hμ hR hs ho hb hn hi

end UniqueCFT
end
