module

public import UniqueCFT.Geometry.Pulse.Adjacent
public import UniqueCFT.Entropy.Pulse.PathArm

/-! The integer endpoint acts on the actual arm by the same motion as
the integrated frame at the end cap. The reverse path gives the inverse
motion, so only one separation argument is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord Set

variable {R h τ k : ℝ} {p q r : Path} {x y : Point}

theorem transport_open (h τ k : ℝ) (w : Path) {U : Set Point} (ho : IsOpen U) :
    IsOpen (transport h τ k w '' U) := by
  let a := duration h w
  let b := endBend h τ k w
  let c := endDrift h τ k w
  let f := move (-a) (-b) (2*b*a-c)
  have he : transport h τ k w '' U = f ⁻¹' U := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      change move (-a) (-b) (2*b*a-c) (move a b c y) ∈ U
      rwa [move_inv]
    · exact fun hz => ⟨f z,hz,move_right_inv _ _ _ _⟩
  rw [he]
  exact ho.preimage (by unfold f move; fun_prop)

theorem adjacent_right (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1/4)
    (hx : x ∈ pathArm R h τ k true q)
    (hy : y ∈ transport h τ k q '' pathArm R h τ k true r) :
    spacelike y x := by
  obtain ⟨z,hz,rfl⟩ := hy
  have he : outside R true z := (show z ∈ rawArm R (duration h r) true
    (pathBend h τ k r) (pathDrift h τ k r) from interior_subset hz).1
  obtain ⟨hb,hc⟩ := trajectory_end k q hh hτ hτ'
  have hs := spacelike_adjacent he (show x ∈ arm R (duration h q) true
    (pathBend h τ k q) (pathDrift h τ k q) from hx)
  rw [hb,hc] at hs
  exact hs

theorem adjacent_left (hh : 0 < h) (hτ : 0 < τ) (hτ' : τ < 1/4)
    (hx : x ∈ pathArm R h τ k false p)
    (hy : y ∈ transport h τ k q '' pathArm R h τ k false q) :
    spacelike x y := by
  obtain ⟨z,hz,rfl⟩ := hy
  have he : outside R false x := (show x ∈ rawArm R (duration h p.reverse) false
    (pathBend h τ k p.reverse) (pathDrift h τ k p.reverse) from interior_subset hx).1
  obtain ⟨hb,hc⟩ := trajectory_end k q.reverse hh hτ hτ'
  have hs := spacelike_adjacent he (show z ∈ arm R (duration h q.reverse) false
    (pathBend h τ k q.reverse) (pathDrift h τ k q.reverse) from hz)
  rw [hb,hc] at hs
  apply (move_spacelike (-duration h q.reverse) (-endBend h τ k q.reverse)
    (endDrift h τ k q.reverse) _ _).mp
  rw [transport_inverse]
  exact hs

end UniqueCFT.Entropy.Pulse
end
