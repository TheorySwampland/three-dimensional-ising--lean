module

public import UniqueCFT.Conformal.Modular.Inclusion.Flow
public import UniqueCFT.Conformal.Modular.Inclusion.Canonical

/-!
# Half-sided modular inclusion in the vector-state setting

The only hypotheses are a common cyclic and separating vector, algebra
inclusion and the positive half-sided action of the outer modular group.
The constructed path carries the full outer algebra onto the inner one.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Inclusion

open Geometry.Wedge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Ω : E} {M N A B C : VonNeumannAlgebra E} {U V : Flow (Motion E)}

def mirror (h : StandardAt M Ω) := modularConjugation (standard h.1 h.2)

structure ReflectedPath (h : StandardAt M Ω) (N : VonNeumannAlgebra E)
    (U : Flow (Motion E)) : Prop where
  path : Geometry.Wedge.Path (canonical Ω) M N U
  reflect : ∀ t x, (mirror h).act (U t x) = U (-t) ((mirror h).act x)

theorem of_halfSided (h : StandardAt M Ω) (k : StandardAt N Ω) (hin : N ≤ M)
    (hs : ∀ t : ℝ, 0 ≤ t → conjugate (boostAt Ω M (Real.exp t)) N ≤ N) :
    ∃ U, ReflectedPath h N U := by
  have he : (standard k.1 k.2).toClosedSubmodule ≤
      (standard h.1 h.2).toClosedSubmodule := localSpace_mono hin Ω
  have hp := h.halfSided k hs
  refine ⟨shift he hp, ⟨?_, ?_, ?_⟩, shift_reflect_left he hp⟩
  · exact shift_vacuum he hp (fun t => unitary_vacuum h.1 h.2 t)
      (fun t => unitary_vacuum k.1 k.2 t)
  · exact move_of_ratio h.1 h.2 k.1 k.2 hin (shift_ratio he hp) (shift_polar he hp)
  · intro r hr t
    rw [h.realized.boost r hr]
    exact shift_scale he hp hr t

variable {h : StandardAt M Ω}

theorem ReflectedPath.reverse (hp : ReflectedPath h N U) (t : ℝ) :
    (mirror h).image (conjugate (U t) M) = conjugate (U (-t)) ((mirror h).image M) := by
  apply VonNeumannAlgebra.ext
  intro A
  rw [Entropy.PulseWord.Algebra.Conjugation.mem_image, mem_conjugate, mem_conjugate,
    Entropy.PulseWord.Algebra.Conjugation.mem_image]
  let J := mirror h
  have hi (t : ℝ) (x : E) : (U t).symm x = U (-t) x := by rw [U.neg]; rfl
  have he : (U t).conjStarAlgEquiv.symm (J.push A) =
      J.push ((U (-t)).conjStarAlgEquiv.symm A) := by
    apply ContinuousLinearMap.ext
    intro x
    change (U t).symm (J.act (A (J.act (U t x)))) =
      J.act ((U (-t)).symm (A (U (-t) (J.act x))))
    unfold J
    rw [hi, hi, hp.reflect, neg_neg, hp.reflect]
  rw [he]

theorem ReflectedPath.combine (hu : ReflectedPath h A U) (hv : ReflectedPath h B V)
    (hc : ∀ s t, Commute (U s) (V t)) (hm : conjugate (U 1) B = C) :
    ∃ W, ReflectedPath h C W := by
  let W : Flow (Motion E) :=
    { atTime := fun t => U t * V t
      add := fun s t => by
        rw [U.add, V.add, mul_assoc, ← mul_assoc (U t), (hc t s).eq]
        simp only [mul_assoc] }
  refine ⟨W, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro t
    change U t (V t _) = _
    rw [hv.path.fix, hu.path.fix]
  · change conjugate (U 1 * V 1) M = C
    rw [conjugate_mul, hv.path.move, hm]
  · intro r hr t
    change _ * (U t * V t) = (U (r*t) * V (r*t)) * _
    rw [← mul_assoc, hu.path.scale _ hr, mul_assoc, hv.path.scale _ hr, mul_assoc]
  · intro t x
    change (mirror h).act (U t (V t x)) = U (-t) (V (-t) _)
    rw [hu.reflect, hv.reflect]

end UniqueCFT.Modular.Inclusion
end
