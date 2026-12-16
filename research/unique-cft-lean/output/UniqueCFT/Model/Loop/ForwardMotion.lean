module

public import UniqueCFT.Model.Loop.Contract
public import UniqueCFT.Model.Fractional

/-! Actual strongly continuous similarities on the completed plane net.
The image convention matches local covariance under inversion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy.Pulse Geometry.Wedge Geometry.Pulse Spectrum Filter Set
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {w : ℕ → ℝ}
    {R : WightmanFamily 2} {Δ r : ℝ}
    (hμ : IsSubsequentialScalingLimit ν p w μ) (hR : IsWightmanReconstruction μ R)
    (hs : IsScaleCovariant μ Δ) {E : Set ℂ} {ι : Type*} {l : Filter ι}

def planarShift (R : WightmanFamily 2) (d : ℂ) :=
  Modular.Table.translation (Diamond.wedgeTranslation R) (plane d)

theorem planarShift_limit (R : WightmanFamily 2) {d : ι → ℂ}
    (hd : Tendsto d l (𝓝 0)) : ToIdentity (fun i => planarShift R (d i)) l := by
  have ht := ((show Continuous plane by fun_prop).tendsto _).comp hd
  rw [show plane 0 = 0 by simp [plane]] at ht
  exact fun x => (Diamond.wedgeTranslation R).tendsto_op ht x

theorem planarShift_image (d : ℂ) (ho : IsOpen E) :
    conjugate (planarShift R d) (planeNet (completedGround hμ hR).net E) =
      planeNet (completedGround hμ hR).net ((fun z => z+d) '' E) := by
  let Y := (fun z => z+d) '' E
  have hy : IsOpen Y := (Homeomorph.addRight d).isOpenMap _ ho
  have he : shifted (plane d) (develop Y) = develop E := by
    rw [shifted_develop]
    congr 1
    exact preimage_image_eq E (Homeomorph.addRight d).injective
  rw [planeNet_open _ ho,planeNet_open _ hy,planarShift,
    Modular.Table.translate_eq (completed_covariant hμ hR),← he]
  exact congrArg _ (image_preimage_eq _ (fun p => ⟨p - plane d,sub_add_cancel _ _⟩))

theorem strength_scale {r : ι → ℝ} (hr : Tendsto r l (𝓝 1)) :
    ToIdentity (fun i => Diamond.dilationUnitary hR hs (r i)) l := by
  intro x
  have hl : Tendsto (fun i => Real.log (r i)) l (𝓝 0) := by
    rw [← Real.log_one]
    exact (Real.continuousAt_log one_ne_zero).tendsto.comp hr
  have he := (((Diamond.scaleGroup hR hs).continuous x).tendsto 0).comp hl
  rw [(Diamond.scaleGroup hR hs).zero] at he
  exact he

theorem strength_image (hr : 0 < r) (ho : IsOpen E) :
    conjugate (Diamond.dilationUnitary hR hs r) (planeNet (completedGround hμ hR).net E) =
      planeNet (completedGround hμ hR).net ((fun z => r • z) '' E) := by
  let V := Diamond.dilationUnitary hR hs r
  let Y := (fun z => r • z) '' E
  have hy : IsOpen Y := (Homeomorph.smulOfNeZero r hr.ne').isOpenMap _ ho
  have hl : Edge.Relabel R V (Edge.scaleLetter Δ (Real.log r)) :=
    Diamond.scaleGroup_vector hR hs _
  have hh := Completion.scale V hl hμ hR (develop E)
  have he : (fun z => r • z) ⁻¹' Y = E :=
    preimage_image_eq E (Homeomorph.smulOfNeZero r hr.ne').injective
  rw [planeNet_open _ ho,planeNet_open _ hy,hh,Real.exp_log hr]
  conv_lhs => rw [← he]
  rw [develop_image_preimage hr.ne']

end UniqueCFT.GNS
end
