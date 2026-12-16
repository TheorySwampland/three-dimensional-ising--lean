module

public import UniqueCFT.Conformal.Pressure.Variation.LensMap
public import UniqueCFT.Conformal.Pressure.ThinAffine
public import UniqueCFT.Entropy.Pulse.Plate

/-! Two local changes of coordinates may independently reverse time.
Once both plates have been identified, the inverse of the second
coordinate map transports the segment and the remainder at once. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord.Algebra
open UniqueCFT.Modular.Inclusion
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {φ ψ : Point → Point} {w : ℝ} {f : Profile}
    {F : LensMap G φ} {E : LensMap G ψ} {T : VonNeumannAlgebra H}
    {W W' : Wedge (spatialGain G.vacuum)}

/-- Prices available in the common local coordinates. -/
def AffinePrices (G : Ground H) : Prop :=
  ∀ {w : ℝ} {g f : Profile}, AffineRemote w g → Small w f →
    Nonempty (AffineTest G.vacuum (Aperture.piece G.net w f) (Aperture.piece G.net w 0)
      (G.net.alg (leftover w g)) (G.net.alg (leftover w 0)))

structure Focused (W : Wedge (spatialGain G.vacuum)) (F : LensMap G φ) (w : ℝ)
    (f : Profile) (T : VonNeumannAlgebra H) where
  P : VonNeumannAlgebra H
  Q : VonNeumannAlgebra H
  plate : Plate W P Q
  g : Profile
  remote : AffineRemote w g
  inner : F.map P = Aperture.piece G.net w f
  whole : F.map Q = Aperture.piece G.net w 0
  rest : F.map plate.rest = T
  side : F.map (join W.background plate.rest) = G.net.alg (leftover w g)

namespace Focused

variable (x : Focused W F w f T)

include x

theorem initial : F.map W.A₀ = join (Aperture.piece G.net w 0) T := by
  rw [← x.plate.split_old,F.map_join,x.whole,x.rest]

theorem final : F.map W.A₁ = join (Aperture.piece G.net w f) T := by
  rw [← x.plate.split_new,F.map_join,x.inner,x.rest]

variable [TopologicalSpace.SeparableSpace H]

theorem price (v : Vacuum G.vacuum) (ha : AffinePrices G) (hf : Small w f) :
    let C := chargeAt G.vacuum (Aperture.piece G.net w f) (Aperture.piece G.net w 0)
      (G.net.alg (leftover w 0))
    (x.plate.opening v).rectangle = C ∧ C ≠ ⊤ := by
  have hs : F.map (x.plate.opening v).side = G.net.alg (leftover w x.g) := x.side
  have hi : Aperture.piece G.net w f ≤ Aperture.piece G.net w 0 :=
    cap_anti (Pressure.oppositeCut_mono _ hf.nonneg) _
  obtain ⟨d⟩ := ha x.remote hf
  refine ⟨?_,d.finite v hi⟩
  rw [(x.plate.rectangle v).charge v,← F.preserve,x.inner,x.whole,hs]
  exact d.eq v hi

def transport (y : Focused W' E w f T) (v : Vacuum G.vacuum) :
    (x.plate.opening v).Transport (y.plate.opening v) := by
  let u := Function.surjInv E.map_surjective
  have hu (A) : E.map (u A) = A := Function.surjInv_eq E.map_surjective A
  refine ⟨fun A => u (F.map A),?_,?_,?_,?_⟩
  · apply E.map_injective
    rw [hu,F.map_commutant,E.map_commutant,x.initial,y.initial]
  · apply E.map_injective
    rw [hu,F.map_commutant,E.map_commutant,x.final,y.final]
  · change u (F.map x.plate.rest) = y.plate.rest
    apply E.map_injective
    rw [hu,x.rest,y.rest]
  · intro P Q A
    change chargeAt G.vacuum (u (F.map P)) (u (F.map Q)) (u (F.map A)) = chargeAt G.vacuum P Q A
    rw [← E.preserve,hu,hu,hu,F.preserve]

end Focused

variable [TopologicalSpace.SeparableSpace H]
    {ι κ : Type*} [Preorder ι] [Preorder κ]
    {r : RailFamily G.vacuum ι} {s : RailFamily G.vacuum κ}
    {a : Placement r} {b : Placement s} {i j : ι × κ}
    {side : Bool} {h₁ : i.1 ≤ j.1} {h₂ : i.2 ≤ j.2}
    {he₁ : r.moving (!side) i.1 = r.moving (!side) j.1}
    {he₂ : s.moving (!side) i.2 = s.moving (!side) j.2}

theorem matched_of_focus (v : Vacuum G.vacuum) (ha : AffinePrices G) (hf : Small w f)
    (x : Focused (a.wedge side h₁ he₁) F w f T)
    (y : Focused (b.wedge side h₂ he₂) E w f T) : Matched a b i j := by
  obtain ⟨hx,hc⟩ := x.price v ha hf
  have hy := (y.price v ha hf).1
  exact ⟨⟨side,h₁,he₁,x.plate.opening v⟩,⟨side,h₂,he₂,y.plate.opening v⟩,
    fun h => hc (hx.symm.trans h),hx.trans hy.symm,⟨x.transport y v⟩⟩

end UniqueCFT.Entropy.Pulse.Variation
end
