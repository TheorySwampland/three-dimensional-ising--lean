module

public import UniqueCFT.Conformal.Pressure.Orbit.Basic

/-! Cyclicity of the reference vector fills its row and column in the
two vacuum orbits, so neither off-diagonal source is lost on compression. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Orbit

open PulseWord.Algebra PulseWord.Algebra.Amplification PulseWord.Algebra.FiniteChain
open UniqueCFT.Modular
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (Ω ψ : H)

omit [CompleteSpace H] in
theorem left_zero (i : Fin 2) : left i 0 (source Ω ψ) = slot i 0 Ω := by
  rw [left, source, map_add, slot_apply, slot_apply, matrixUnit_apply,
    matrixUnit_apply, put_apply, put_apply, ite_eq_left rfl, ite_eq_right (by decide), map_zero, add_zero]
  rfl

omit [CompleteSpace H] in
theorem left_one (i : Fin 2) : left i 1 (source Ω ψ) = slot i 1 ψ := by
  rw [left, source, map_add, slot_apply, slot_apply, matrixUnit_apply,
    matrixUnit_apply, put_apply, put_apply, ite_eq_right (by decide), ite_eq_left rfl, map_zero, zero_add]
  rfl

omit [CompleteSpace H] in
theorem right_zero (i : Fin 2) : right i 0 (source Ω ψ) = slot 0 i Ω := by
  rw [right, source, map_add, slot_apply, slot_apply, diag_put, diag_put,
    matrixUnit_apply, matrixUnit_apply, put_apply, put_apply, ite_eq_left rfl, ite_eq_right (by decide),
    map_zero, map_zero, add_zero]
  rfl

omit [CompleteSpace H] in
theorem right_one (i : Fin 2) : right i 1 (source Ω ψ) = slot 1 i ψ := by
  rw [right, source, map_add, slot_apply, slot_apply, diag_put, diag_put,
    matrixUnit_apply, matrixUnit_apply, put_apply, put_apply, ite_eq_right (by decide), ite_eq_left rfl,
    map_zero, map_zero, zero_add]
  rfl

variable {M Ω ψ}

private theorem orbit_slot {N : VonNeumannAlgebra (Pair H)} (h : UniqueCFT.Modular.Cyclic M Ω)
    (i j : Fin 2) (x : H)
    (hm : ∀ X ∈ M, ∃ Z ∈ N, Z (source Ω ψ) = slot i j (X Ω)) :
    slot i j x ∈ Support.orbit N (source Ω ψ) := by
  refine closure_mono ?_ (image_closure_subset_closure_image
    (slot (H := H) i j).continuous ⟨x, h x, rfl⟩)
  rintro _ ⟨_,⟨X,rfl⟩,rfl⟩
  obtain ⟨Z,hz,he⟩ := hm X.val X.property
  exact ⟨⟨Z,hz⟩,he⟩

theorem first_column (h : UniqueCFT.Modular.Cyclic M Ω) (ψ : H) (i : Fin 2) (x : H) :
    slot i 0 x ∈ Support.orbit (algebra 2 M) (source Ω ψ) := by
  apply orbit_slot h
  intro X hX
  refine ⟨diag (Fin 2) (diag (Fin 2) X) * left i 0,
    mul_mem (le_join_left _ _ (diag_mem _ (diag_mem _ hX))) (left_mem _ _ _), ?_⟩
  rw [mul_apply_eq_comp, left_zero, slot_apply, diag_put, diag_put]
  rfl

theorem first_row (h' : UniqueCFT.Modular.Cyclic M.commutant Ω) (ψ : H) (i : Fin 2) (x : H) :
    slot 0 i x ∈ Support.orbit (algebra 2 M).commutant (source Ω ψ) := by
  apply orbit_slot h'
  intro X hX
  have ha : Apart M M.commutant := by rw [Apart, VonNeumannAlgebra.commutant_commutant]
  refine ⟨diag (Fin 2) (diag (Fin 2) X) * right i 0,
    mul_mem ((ampli_apart (Fin 2) (lift_apart _ ha)).symm (diag_mem _ (diag_mem _ hX)))
      (right_mem _ _ _), ?_⟩
  rw [mul_apply_eq_comp, right_zero, slot_apply, diag_put, diag_put]
  rfl

theorem slot00_mem (h : UniqueCFT.Modular.Cyclic M Ω)
    (h' : UniqueCFT.Modular.Cyclic M.commutant Ω) (ψ x : H) :
    slot 0 0 x ∈ K M Ω ψ := ⟨first_column h ψ 0 x, first_row h' ψ 0 x⟩

theorem slot01_mem (h' : UniqueCFT.Modular.Cyclic M.commutant Ω) (ψ : H) :
    slot 0 1 ψ ∈ K M Ω ψ := by
  refine ⟨?_, first_row h' ψ 1 ψ⟩
  exact left_one Ω ψ 0 ▸ Support.orbit_mem _ (source Ω ψ) (left_mem M 0 1)

theorem slot10_mem (h : UniqueCFT.Modular.Cyclic M Ω) (ψ : H) :
    slot 1 0 ψ ∈ K M Ω ψ := by
  refine ⟨first_column h ψ 1 ψ, ?_⟩
  exact right_one Ω ψ 0 ▸ Support.orbit_mem _ (source Ω ψ) (right_mem M 0 1)

end UniqueCFT.Entropy.Pressure.Orbit
end

