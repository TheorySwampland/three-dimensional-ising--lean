module

public import UniqueCFT.Conformal.Modular.Table.Jump
public import UniqueCFT.Conformal.Modular.Table.Translation
public import UniqueCFT.Geometry.RayCut.Region

/-! A countable exceptional set of radii suffices for all apex positions.
The argument first fixes the apex, and only then translates the entire
right intersection. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table

open Geometry.Wedge Geometry.RayCut Filter Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : Translation H} {N : Net H} {r a : ℝ}

theorem right_tube (ht : T.Covariant N.alg)
    (h : RightRegular (fun t => N.alg (tube 0 t t)) a) (r : ℝ) :
    RightRegular (fun t => N.alg (tube r t t)) a := by
  let U := translation T (r, 0, 0)
  have hu (t : ℝ) : conjugate U (N.alg (tube 0 t t)) = N.alg (tube r t t) := by
    rw [show U = translation T (r, 0, 0) from rfl, translate_eq ht, translate_zero]
  constructor
  · rintro _ ⟨t, he, rfl⟩
    exact N.mono (tube_mono (le_of_lt he) (le_of_lt he))
  · intro P hp
    have hi : conjugate U⁻¹ P ≤ N.alg (tube 0 a a) := by
      apply h.2
      rintro _ ⟨t, he, rfl⟩
      have hh := conjugate_mono U⁻¹ (hp (mem_image_of_mem _ he))
      change conjugate U⁻¹ P ≤ conjugate U⁻¹ (N.alg (tube r t t)) at hh
      rwa [← hu, conjugate_inv] at hh
    have he := conjugate_mono U hi
    rwa [hu, ← conjugate_mul, mul_inv_cancel, conjugate_one] at he

theorem regular_bound (h : RightRegular (fun t => N.alg (tube r t t)) a) :
    IsGLB (Set.range fun b : Set.Ioi a => N.alg (tube r b b)) (N.alg (tube r a a)) := by
  unfold RightRegular at h
  rw [show Set.range (fun b : Set.Ioi a => N.alg (tube r b b)) =
    (fun b => N.alg (tube r b b)) '' Set.Ioi a by
      ext Y
      simp only [Set.mem_range, Subtype.exists, Set.mem_Ioi, Set.mem_image, exists_prop]]
  exact h

theorem countable_tube_jump [TopologicalSpace.SeparableSpace H] (ht : T.Covariant N.alg) :
    {a : ℝ | ∃ r, ¬ RightRegular (fun t => N.alg (tube r t t)) a}.Countable := by
  have hm : Monotone (fun t => N.alg (tube 0 t t)) :=
    fun _ _ h => N.mono (tube_mono h h)
  refine (countable_jump hm).mono ?_
  rintro a ⟨r, hr⟩ ha
  exact hr (right_tube ht ha r)

end UniqueCFT.Modular.Table
end
