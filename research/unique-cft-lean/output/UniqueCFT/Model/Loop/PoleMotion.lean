module

public import UniqueCFT.Model.Loop.MixedKelvin
public import UniqueCFT.Model.Uniqueness
public import UniqueCFT.Lattice.Curve.Inversion
public import UniqueCFT.Model.Loop.MixedClip

/-! Moving mixed measurements through a chosen pole. The same unitary
transports the interior condition and the unbounded exterior probe. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Geometry.Wedge Geometry.Kelvin Entropy Entropy.Planar Entropy.Pulse Spectrum Narrow Set
open Entropy.PulseWord.Algebra
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {Δ : ℝ} {c : ℂ}
    {B P E T D : Set ℂ} {u : Motion (space R)}

structure PoleMotion (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (c : ℂ) (u : Motion (space R)) : Prop where
  vacuum : u (GNS.vacuum R) = GNS.vacuum R
  plane : ∀ U, IsOpen U → planeNet (completedGround hμ hR).net (punctured c U) =
    conjugate u (planeNet (completedGround hμ hR).net U)
  record : ∀ P, CurveCover (frontier P) → CurveCover (frontier (punctured c P)) →
    diagonal hμ hR (punctured c P) = conjugate u (diagonal hμ hR P)

theorem pole_motion (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ) (c : ℂ) :
    ∃ u, PoleMotion hμ hR c u := by
  obtain ⟨v,hv,he⟩ := mixed_similarity hμ hR hs 1 (-c) (zero_lt_one : (0:ℝ) < 1)
  obtain ⟨w,hw,hf⟩ := mixed_kelvin hμ hR (conformal_field_of_scale_limit hμ hs)
  have hg : (fun z : ℂ => rotation 1 ((1:ℝ) • z) - -c) = fun z => c + z := by
    funext z
    rw [one_smul,rotation_apply,Circle.coe_one,one_mul,sub_neg_eq_add,add_comm]
  rw [hg] at he
  have hm (U : Set ℂ) := hf ((fun z => c+z) ⁻¹' U) (punctured c U)
    (fun z hz => ⟨fun h => h.2,fun h => ⟨hz,h⟩⟩)
  refine ⟨w*v,show w (v _) = _ by rw [hv,hw],?_,?_⟩
  · intro U ho
    rw [(hm U).1 (ho.preimage (continuous_const.add continuous_id)) (punctured_open c ho),
      (he U).1 ho,conjugate_mul]
  · intro P hp hp'
    rw [(hm P).2 (translated_cover c hp) hp',(he P).2,conjugate_mul]

namespace PoleMotion

variable (m : PoleMotion hμ hR c u) (hp : CurveCover (frontier P))
    (hp' : CurveCover (frontier (punctured c P)))
include m hp hp'

theorem map (ho : IsOpen B) :
    mixed hμ hR (punctured c B) (punctured c P) = conjugate u (mixed hμ hR B P) := by
  rw [mixed,mixed,m.plane B ho,m.record P hp hp',conjugate_join]

theorem exact (hb : IsOpen B) (hd : IsOpen D) (hi : Disjoint D (B ∪ P))
    (he : (mixed hμ hR D P).commutant = mixed hμ hR B P) :
    Sweep.Curve.MixedExact (planeNet (completedGround hμ hR).net)
      (diagonal hμ hR) (punctured c B) (punctured c P) := by
  have hs := punctured_disjoint c hi
  rw [punctured_union] at hs
  have hh : punctured c D ⊆ (closure (punctured c B ∪ punctured c P))ᶜ :=
    disjoint_left.mp (PlanePartition.away_closure (punctured_open c hd) hs)
  have hi' : (mixed hμ hR (punctured c D) (punctured c P)).commutant =
      mixed hμ hR (punctured c B) (punctured c P) := by
    rw [m.map hp hp' hd,m.map hp hp' hb,conjugate_commutant,he]
  exact (anti (join_mono ((completed_local hμ hR).isotone hh) le_rfl)).trans_eq hi'

theorem fee (hb : IsOpen B) (ht : IsOpen T) (he : IsOpen E) :
    chargeAt (GNS.vacuum R) (mixed hμ hR (punctured c B) (punctured c P))
      (mixed hμ hR (punctured c B ∪ punctured c T) (punctured c P))
      (planeNet (completedGround hμ hR).net (punctured c E)) =
    chargeAt (GNS.vacuum R) (mixed hμ hR B P) (mixed hμ hR (B ∪ T) P)
      (planeNet (completedGround hμ hR).net E) := by
  rw [← punctured_union,m.map hp hp' hb,m.map hp hp' (hb.union ht),m.plane E he]
  simpa only [m.vacuum] using chargeAt_conjugate u (vacuum_information R).unit
    (mixed hμ hR B P) (mixed hμ hR (B ∪ T) P) (planeNet (completedGround hμ hR).net E)

end PoleMotion
end UniqueCFT.GNS
end
