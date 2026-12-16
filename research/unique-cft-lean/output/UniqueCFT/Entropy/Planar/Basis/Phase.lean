module

public import UniqueCFT.Entropy.Planar.Basis.Polar
public import UniqueCFT.Entropy.Planar.Basis.Rank

/-! Polar normalization preserves the two support conditions of a
column. A family of disjoint events that are conditionally positive
therefore gives arbitrarily many orthonormal columns. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Basis

open Polar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q x y : Op H} {S : VonNeumannAlgebra H}

theorem phase_mul_zero (x y : Op H) : phase x * y = 0 ↔ x * y = 0 := by
  constructor
  · intro he
    exact ContinuousLinearMap.ext fun v => (phase_zero_iff x (y v)).mp (DFunLike.congr_fun he v)
  · intro he
    exact ContinuousLinearMap.ext fun v => (phase_zero_iff x (y v)).mpr (DFunLike.congr_fun he v)

theorem phase_mul_eq (h : x * y = x) : phase x * y = phase x := by
  rw [← sub_eq_zero]
  have he : phase x * (y - 1) = 0 :=
    (phase_mul_zero _ _).mpr (by rw [mul_sub, h, mul_one, sub_self])
  rwa [mul_sub, mul_one] at he

theorem mul_phase_eq (h : y * x = x) : y * phase x = phase x := by
  have he : (y - 1) * phase x = 0 :=
    (mul_phase_eq_zero_iff _ _).mpr (by rw [sub_mul, h, one_mul, sub_self])
  rwa [sub_mul, one_mul, sub_eq_zero] at he

/-- The range of the phase contains every value of the original map. -/
theorem range_phase (x : Op H) : phase x * star (phase x) * x = x := by
  have he : (phase x * star (phase x) - 1) * x = 0 :=
    (mul_phase_eq_zero_iff _ _).mp (by rw [sub_mul, phase_partial, one_mul, sub_self])
  rwa [sub_mul, one_mul, sub_eq_zero] at he

theorem initial_full (hq : IsStarProjection Q) (hs : x * Q = x)
    (hinj : ∀ y, x y = 0 → Q y = 0) : star (phase x) * phase x = Q := by
  have he : phase x * (star (phase x) * phase x - Q) = 0 := by
    rw [mul_sub, ← mul_assoc, phase_partial, phase_mul_eq hs, sub_self]
  have hz := (phase_mul_zero _ _).mp he
  have hv : Q * (star (phase x) * phase x - Q) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    exact hinj _ (DFunLike.congr_fun hz v)
  rwa [mul_sub, ← mul_assoc, supported_star hq (phase_mul_eq hs),
    hq.isIdempotentElem.eq, sub_eq_zero] at hv

theorem reserve_columns (hQ : Q ∈ S) (hq : IsStarProjection Q) (h : Reserve Q S) (n : ℕ) :
    ∃ v : Fin n → Op H, Columns Q S Finset.univ v := by
  obtain ⟨P, hm, hp, hd, hi⟩ := h n
  let v := fun i => phase (P i * Q)
  have hs (i) : P i * Q * Q = P i * Q := by rw [mul_assoc, hq.isIdempotentElem.eq]
  have he (i) : P i * v i = v i :=
    mul_phase_eq (by rw [← mul_assoc, (hp i).isIdempotentElem.eq])
  refine ⟨v, fun i _ => phase_mem (mul_mem (hm i) hQ), fun i _ => phase_mul_eq (hs i), ?_⟩
  intro i _ j _
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    exact initial_full hq (hs i) (hi i)
  · rw [ite_eq_right hij]
    have hh : star (v i) * P i = star (v i) := by
      simpa only [star_mul, (hp i).isSelfAdjoint.star_eq] using star_eq_right (he i)
    rw [← hh, ← he j, mul_assoc, ← mul_assoc (P i), hd i j hij, zero_mul, mul_zero]

end UniqueCFT.Entropy.Planar.Basis
end
