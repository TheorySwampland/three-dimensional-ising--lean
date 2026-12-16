module

public import UniqueCFT.Conformal.Pressure.Variation.Pull
public import UniqueCFT.Entropy.Pulse.Variation.Window
import Mathlib.Tactic.Linarith

/-! The fixed exterior and the remainder fill the entire outside of
the marked opening. In the common frame, the two rejoining identities
thus follow from the corresponding affine aperture identities. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord.Algebra Set Pressure
open UniqueCFT.Modular.Inclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {φ : Point → Point} {w : ℝ} {g f : Profile}
    {A A' B : Set Point}

theorem Window.remote_small (h : Window w g f A A' B) : AffineRemote w g := by
  have hw := h.small.pos
  refine ⟨hw,h.remote.slope,fun x hx => h.remote.flat _ ?_,fun z hz hu =>
    h.remote.project z ?_ ?_⟩
  · linarith only [hw,hx]
  · linarith only [hw,hz]
  · linarith only [hw,hu]

theorem Focused.of_slice (W : Wedge (spatialGain G.vacuum)) (F : LensMap G φ)
    (ho : Continuous φ) (hu : Function.Surjective φ) (D : CutData K.system)
    (hh : HorizontalRemoval G.net) (hr : Sweep.PlanarRigid G.vacuum (planeNet G.net))
    (hp : Propagates G.net) (hg : AffineRemote w g) (hf : Small w f)
    (h₀ : F.map W.A₀ = G.net.alg A) (h₁ : F.map W.A₁ = G.net.alg A')
    (hb : F.map W.background = G.net.alg B)
    (hu₀ : F.map W.U₀ = oppositeCut G.net g)
    (hu₁ : F.map W.U₁ = oppositeCut G.net (g+f))
    (h : Sliced G.net G.vacuum w g f A A' B) :
    Nonempty (Focused W F w f (G.net.alg (A ∩ Short.outside w))) := by
  refine of_map W F ho hu hg hf h₀ h₁ hb ?_ ?_ h
  · apply F.map_injective
    rw [F.map_join,F.map_commutant,h₀,hb,hu₀,Budget.commutant_opposite D hg.continuous
      hg.subquadratic,← h.split_old,join_assoc,join_comm _ (G.net.alg B),h.side]
    have hj := Aperture.affine_rejoin D hh hr hp hg (Small.zero hf.pos)
    rw [add_zero] at hj
    exact hj
  · apply F.map_injective
    rw [F.map_join,F.map_commutant,h₁,hb,hu₁,Budget.commutant_opposite D
      (hg.continuous.add hf.continuous) (hg.sum_subquadratic hf),← h.split_new,join_assoc,
      join_comm _ (G.net.alg B),h.side]
    have hj := Aperture.affine_rejoin D hh hr hp hg hf
    exact hj

end UniqueCFT.Entropy.Pulse.Variation
end
