module

public import UniqueCFT.Conformal.Pressure.Thin
public import UniqueCFT.Conformal.Pressure.Regular
public import UniqueCFT.Entropy.Pulse.Comparison

/-!
# Opposite cuts in a signed background comparison

The larger test is controlled by pressure on the reflected cut. The
two numerical errors are full conditional charges of genuine openings,
on planes with possibly different boost parameters.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge PulseWord.Algebra Sweep Pressure Filter
open UniqueCFT.Modular.Inclusion
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {f : Profile}
    {P Q A B E X : VonNeumannAlgebra H}

structure Enlargement (N : Net H) (f : Profile)
    (A B E X : VonNeumannAlgebra H) : Prop where
  cover : A ≤ join B X
  cross : N.cut (-f) ≤ join (N.cut 0) E
  apart : Apart (join (N.cut 0) E) X
  approx : Approximable X

theorem Enlargement.added (d : Enlargement G.net f A B E X) (D : CutData K.system)
    (hΩ : ‖G.vacuum‖ = 1) (hf : Direction f) (hB : Approximable B)
    (h₀ : join Q B = G.net.cut 0) (h₁ : join P B = G.net.cut f) :
    AddedPair G.vacuum P Q A B E X (G.net.cut (-f)) := by
  have hs := d.apart.mono (le_join_left _ _) le_rfl
  have hb : B ≤ G.net.cut 0 := (le_join_right Q B).trans_eq h₀
  refine ⟨d.cover,by rw [h₀]; exact d.cross,hs.mono hb le_rfl,by rw [h₀]; exact d.apart,
    hB,d.approx,?_⟩
  rw [h₀,h₁]
  exact opposite_profile_charge D hΩ hf (d.apart.mono d.cross le_rfl)

/-- Only geometric hypotheses remain in the two opening sequences. -/
structure ThinBracket (G : Ground H) (f : Profile)
    (P Q A B : VonNeumannAlgebra H) where
  flat : join Q B = G.net.cut 0
  raised : join P B = G.net.cut f
  direction : Direction f
  approx : Approximable B
  E : ℕ → VonNeumannAlgebra H
  X : ℕ → VonNeumannAlgebra H
  F : ℕ → VonNeumannAlgebra H
  Y : ℕ → VonNeumannAlgebra H
  removed : ∀ᶠ n in atTop, Nonempty (RemovedPair G.vacuum P Q A B
    (G.net.cut 0).commutant (E n) (X n))
  added : ∀ᶠ n in atTop, Enlargement G.net f A B (F n) (Y n)
  small : SeparatedTilt G.net atTop E X
  large : SeparatedTilt G.net atTop (fun n => (mirror G.base).image (F n))
    (fun n => (mirror G.base).image (Y n))

def ThinBracket.bracket (d : ThinBracket G f P Q A B) (D : CutData K.system)
    (v : Vacuum G.vacuum) (hp : PlanarLocal (planeNet G.net))
    (h : ThinControl G.vacuum (planeNet G.net)) : Bracket G.vacuum P Q A B where
  opposite := (G.net.cut 0).commutant
  removedLeft := d.E
  removedRight := d.X
  addedLeft := d.F
  addedRight := d.Y
  reflected := G.net.cut (-f)
  smaller := d.removed
  larger := d.added.mono fun _ he => he.added D v.unit d.direction d.approx d.flat d.raised
  lower := d.small.tendsto K v hp h
  upper := by rw [d.flat]; exact d.large.tendsto_reflected K v hp h

theorem ThinBracket.eq (d : ThinBracket G f P Q A B) (D : CutData K.system)
    (v : Vacuum G.vacuum) (hp : PlanarLocal (planeNet G.net))
    (h : ThinControl G.vacuum (planeNet G.net)) (hpq : P ≤ Q) (hb : Apart Q B) :
    chargeAt G.vacuum P Q A = chargeAt G.vacuum P Q B :=
  (d.bracket D v hp h).eq v hpq hb

end UniqueCFT.Entropy.Pulse
end
