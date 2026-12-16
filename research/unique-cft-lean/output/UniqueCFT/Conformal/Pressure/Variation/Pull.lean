module

public import UniqueCFT.Conformal.Pressure.Variation.Plate
public import UniqueCFT.Entropy.Pulse.Variation.Split
import Mathlib.Tactic.Linarith

/-! Recover a plate in its original coordinates. Cyclicity follows
from the nonempty open part of the marked box. All other assertions
are algebraic identities on the common image. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord.Algebra Set
open UniqueCFT.Modular.Inclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {φ : Point → Point} {w : ℝ} {g f : Profile}
    {P Q : VonNeumannAlgebra H} {A A' B : Set Point}

theorem LensMap.closed_of_map (F : LensMap G φ) (hc : ClosedOver (F.map P) (F.map Q)) :
    ClosedOver P Q := by
  rw [ClosedOver,← cap_cap]
  apply F.map_injective
  rw [F.map_cap,F.map_cap]
  exact hc.cap_cap_eq

theorem LensMap.cyclic_of_piece (F : LensMap G φ)
    (ho : Continuous φ) (hu : Function.Surjective φ) (hf : Small w f)
    (he : F.map P = Aperture.piece G.net w f) : Cyclic P G.vacuum := by
  let U := region f ∩ develop (Short.box w)
  have hU : IsOpen U := (isOpen_region _).inter (isOpen_develop (open_rectangle _ _ _))
  let z : ℂ := ⟨0,w/2⟩
  have h₀ : plane z ∈ U := by
    refine ⟨mem_region_of_bound hf.height (half_pos hf.pos)
      (show w/64 < w/2 by linarith only [hf.pos]),?_⟩
    change z ∈ plane ⁻¹' develop (Short.box w)
    rw [plane_develop]
    exact ⟨⟨neg_lt_zero.mpr hf.pos,hf.pos⟩,half_pos hf.pos,half_lt_self hf.pos⟩
  obtain ⟨p,hp⟩ := hu (plane z)
  refine PulseWord.Algebra.Cyclic.mono (P := G.net.alg (φ ⁻¹' U))
    (G.cyclic _ (hU.preimage ho) ⟨p,show φ p ∈ U by rwa [hp]⟩) ?_
  rw [← F.map_le,F.map_alg _ (hU.preimage ho),hu.image_preimage,he]
  exact Aperture.inner G.locality w f

theorem Focused.of_map (W : Wedge (spatialGain G.vacuum)) (F : LensMap G φ)
    (ho : Continuous φ) (hu : Function.Surjective φ) (hg : AffineRemote w g) (hf : Small w f)
    (h₀ : F.map W.A₀ = G.net.alg A) (h₁ : F.map W.A₁ = G.net.alg A')
    (hb : F.map W.background = G.net.alg B)
    (hj : join W.A₀ W.background = W.U₀.commutant)
    (hj' : join W.A₁ W.background = W.U₁.commutant)
    (h : Sliced G.net G.vacuum w g f A A' B) :
    Nonempty (Focused W F w f (G.net.alg (A ∩ Short.outside w))) := by
  obtain ⟨P,hP⟩ := F.map_surjective (Aperture.piece G.net w f)
  obtain ⟨Q,hQ⟩ := F.map_surjective (Aperture.piece G.net w 0)
  obtain ⟨T,hT⟩ := F.map_surjective (G.net.alg (A ∩ Short.outside w))
  let p : Plate W P Q := by
    refine ⟨T,?_,?_,?_,?_,?_,hj,hj',?_,F.cyclic_of_piece ho hu hf hP⟩
    · apply F.map_injective
      rw [F.map_join,hQ,hT,h₀,h.split_old]
    · apply F.map_injective
      rw [F.map_join,hP,hT,h₁,h.split_new]
    · rw [← F.map_apart,hQ,hT]
      exact h.separate
    · apply F.closed_of_map
      rw [hQ,hT]
      exact h.closed_old
    · apply F.closed_of_map
      rw [hP,hT]
      exact h.closed_new
    · apply F.test_of_map
      rw [hT]
      exact h.test
  refine ⟨P,Q,p,g,hg,hP,hQ,?_,?_⟩
  · exact hT
  · change F.map (join W.background T) = _
    rw [F.map_join,hb,hT]
    exact h.side

end UniqueCFT.Entropy.Pulse.Variation
end
