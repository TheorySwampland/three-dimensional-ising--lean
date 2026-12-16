module

public import UniqueCFT.Conformal.Pressure.Compact

/-! Vertical translation transports a local density without a change
of price or a change in its horizontal interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge PulseWord.Algebra UniqueCFT.Modular.Inclusion Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {X : VonNeumannAlgebra H} {b : Profile}
    {I : Set ℝ} {C x : ℝ}

theorem vertical_opposite_image (c : ℝ) (b : Profile) :
    nullMove 0 0 c '' opposite b = opposite (const c + b) := by
  have he : -(const c+b) = const (-c) + -b := by rw [neg_add]; rfl
  rw [opposite, opposite, he, ← vertical_image]
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨reflect q,hq,by simp [reflect,nullMove,add_comm]⟩
  · rintro ⟨q,hq,heq⟩
    refine ⟨reflect q,?_,?_⟩
    · change reflect (reflect q) ∈ region (-b)
      simpa [reflect] using hq
    · simpa [nullMove,reflect,add_comm] using congrArg reflect heq

variable (K : Kinematics G) (hΩ : ‖G.vacuum‖ = 1)

theorem vertical_opposite (c : ℝ) (b : Profile) :
    conjugate (K.weyl.vertical c) (oppositeCut G.net b) = oppositeCut G.net (const c + b) := by
  rw [oppositeCut, K.vertical_image _ _ (isOpen_opposite _), vertical_opposite_image]
  rfl

include hΩ

theorem LocalDensity.vertical (d : LocalDensity G X b I C) (c : ℝ) :
    LocalDensity G (conjugate (K.weyl.vertical c) X) (const c + b) I C := by
  obtain ⟨M,hM⟩ := d.bounded
  obtain ⟨ρ,hρ,h⟩ := d.small
  refine ⟨⟨|c|+M,fun y => (abs_add_le c (b y)).trans (add_le_add_right (hM y) _)⟩,
    ρ,hρ,?_⟩
  intro f hf hs hi hm
  obtain ⟨ha,hc⟩ := h f hf hs hi hm
  rw [stepCost,add_assoc,← vertical_opposite K,← vertical_opposite K,
    chargeAt_fixed _ hΩ (K.vacuum_vertical _)]
  exact ⟨ha.conjugate _,hc⟩

theorem LocalRoom.vertical (d : LocalRoom G X b x) (c : ℝ) :
    LocalRoom G (conjugate (K.weyl.vertical c) X) (const c + b) x := by
  obtain ⟨Y,g,I,C,hY,ho,hx,hd,he⟩ := d
  refine ⟨_,_,I,C,conjugate_mono _ hY,ho,hx,hd.vertical K hΩ c,?_⟩
  rwa [add_sub_add_left_eq_sub]

end UniqueCFT.Entropy.Pressure
end
