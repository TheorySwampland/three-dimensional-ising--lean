module

public import UniqueCFT.Lattice.Strip.Window.Dual.Complexify
public import UniqueCFT.Entropy.Kosaki.Tensor.Basic

/-! Transfer a full corner to the real form using the separating
property of its range for the commutant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior.RealForm

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace E] [CompleteSpace H]
    (F : RealForm E H)
    {A : VonNeumannAlgebra H} {P X : H →L[ℂ] H} {p x : E →L[ℝ] E}

omit [CompleteSpace E] [CompleteSpace H] in
theorem mul_extends (hP : F.Extends P p) (hX : F.Extends X x) :
    F.Extends (P * X) (p * x) := by
  intro v
  change P (X (F.lift v)) = F.lift (p (x v))
  rw [hX, hP]

omit [CompleteSpace E] [CompleteSpace H] in
theorem real_eq {y : E →L[ℝ] E} (h : F.Extends X x) (h' : F.Extends X y) : x = y := by
  apply ContinuousLinearMap.ext
  intro v
  exact (F.retract _).symm.trans ((congrArg F.proj ((h v).symm.trans (h' v))).trans
    (F.retract _))

theorem selfAdjoint (he : F.Extends X x) (hs : IsSelfAdjoint X) : IsSelfAdjoint x := by
  have h := F.extends_star he
  rw [hs.star_eq] at h
  exact F.real_eq h he

theorem projection (he : F.Extends P p) (hs : IsStarProjection P) : IsStarProjection p := by
  refine ⟨?_, F.selfAdjoint he hs.2⟩
  have h := F.mul_extends he he
  rw [show P * P = P from hs.1] at h
  exact F.real_eq h he

/-- It suffices to test totality on a family of real window readings. -/
theorem total_of_annihilator (hp : F.Extends P p) {S : Set (H →L[ℂ] H)}
    (he : ∀ X ∈ S, ∃ x ∈ F.restriction A, F.Extends X x)
    (ht : ∀ T : H →L[ℂ] H, (∀ X ∈ S, T * X * P = 0) → T = 0) :
    (Submodule.span ℝ {z | ∃ x ∈ F.restriction A, ∃ y, z = x (p y)}).topologicalClosure = ⊤ := by
  let G := (Submodule.span ℝ
    {z | ∃ x ∈ F.restriction A, ∃ y, z = x (p y)}).topologicalClosure
  let d := 1 - G.starProjection
  have hz : F.complexify d = 0 := by
    apply ht
    intro X hX
    obtain ⟨x, hx, he'⟩ := he X hX
    apply F.ext_lift
    intro v
    change F.complexify d (X (P (F.lift v))) = 0
    rw [hp, he', F.complexify_lift]
    have hm : x (p v) ∈ G := Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨x, hx, v, rfl⟩)
    change F.lift (x (p v) - G.starProjection (x (p v))) = 0
    rw [Submodule.starProjection_eq_self_iff.mpr hm, sub_self, map_zero]
  refine eq_top_iff.mpr ?_
  intro v _
  have h := F.complexify_lift d v
  rw [hz, zero_apply] at h
  have hd : d v = 0 := (F.retract (d v)).symm.trans
    ((congrArg F.proj h.symm).trans (map_zero _))
  exact Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp hd).symm

end UniqueCFT.StripWindow.Interior.RealForm
end
