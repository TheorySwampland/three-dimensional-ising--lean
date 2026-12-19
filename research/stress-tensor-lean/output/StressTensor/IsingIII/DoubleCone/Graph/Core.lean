module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! Graph transport by a common unitary on both coordinates. The spanning
families may use different index types and different localization predicates. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Continuous linear changes of variables take closed linear spans
to the closed linear spans of the image families. -/
theorem map_span_closure {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (W : X ≃L[ℂ] Y) (S : Set X) :
    (Submodule.span ℂ S).topologicalClosure.map W.toLinearEquiv.toLinearMap =
      (Submodule.span ℂ (W '' S)).topologicalClosure := by
  have he : (Submodule.span ℂ S).topologicalClosure.map W.toLinearEquiv.toLinearMap =
      ((Submodule.span ℂ S).map W.toLinearEquiv.toLinearMap).topologicalClosure := by
    apply SetLike.coe_injective
    rw [Submodule.map_coe, Submodule.topologicalClosure_coe, Submodule.topologicalClosure_coe,
      Submodule.map_coe]
    exact W.toHomeomorph.image_closure _
  rw [he, Submodule.map_span]
  rfl

/-- The diagonal action in the ordinary product space of operator graphs. -/
def diagonal (V : E ≃ₗᵢ[ℂ] E) : (E × E) ≃L[ℂ] (E × E) :=
  V.toContinuousLinearEquiv.prodCongr V.toContinuousLinearEquiv

theorem diagonal_apply (V : E ≃ₗᵢ[ℂ] E) (x y : E) : diagonal V (x, y) = (V x, V y) := rfl

/-- Equality of the two graphs after the same change of variables on
input and output. -/
def Transport (V : E ≃ₗᵢ[ℂ] E) (G H : Submodule ℂ (E × E)) : Prop :=
  ∀ x y, (x, y) ∈ G ↔ (V x, V y) ∈ H

variable {V : E ≃ₗᵢ[ℂ] E} {G H : Submodule ℂ (E × E)}

theorem Transport.symm (h : Transport V G H) : Transport V.symm H G := by
  intro x y
  simpa only [LinearIsometryEquiv.apply_symm_apply] using (h (V.symm x) (V.symm y)).symm

theorem transport_iff_map :
    Transport V G H ↔ G.map (diagonal V).toLinearEquiv.toLinearMap = H := by
  constructor
  · intro h
    apply Submodule.ext
    rintro ⟨x, y⟩
    rw [Submodule.mem_map_equiv]
    exact (h.symm x y).symm
  · intro h x y
    rw [← h, Submodule.mem_map_equiv]
    change _ ↔ (V.symm (V x), V.symm (V y)) ∈ G
    rw [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]

theorem Transport.map_eq (h : Transport V G H) :
    G.map (diagonal V).toLinearEquiv.toLinearMap = H :=
  transport_iff_map.mp h

theorem of_image (V : E ≃ₗᵢ[ℂ] E) {S T : Set (E × E)}
    (hG : G = (Submodule.span ℂ S).topologicalClosure)
    (hH : H = (Submodule.span ℂ T).topologicalClosure)
    (he : diagonal V '' S = T) : Transport V G H := by
  rw [transport_iff_map, hG, hH, map_span_closure, he]

variable {ι κ : Type*} {P : ι → Prop} {Q : κ → Prop} {X Y : ι → E} {X' Y' : κ → E}

/-- Match both coordinates of each generating pair in both directions.
Several words may give the same vector or the same graph element. -/
theorem of_core (V : E ≃ₗᵢ[ℂ] E)
    (hG : G = (Submodule.span ℂ {p | ∃ i, P i ∧ p = (X i, Y i)}).topologicalClosure)
    (hH : H = (Submodule.span ℂ {p | ∃ j, Q j ∧ p = (X' j, Y' j)}).topologicalClosure)
    (hf : ∀ i, P i → ∃ j, Q j ∧ V (X i) = X' j ∧ V (Y i) = Y' j)
    (hb : ∀ j, Q j → ∃ i, P i ∧ V (X i) = X' j ∧ V (Y i) = Y' j) : Transport V G H := by
  apply of_image V hG hH
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    obtain ⟨j, hj, hx, hy⟩ := hf i hi
    exact ⟨j, hj, Prod.ext hx hy⟩
  · rintro _ ⟨j, hj, rfl⟩
    obtain ⟨i, hi, hx, hy⟩ := hb j hj
    exact ⟨(X i, Y i), ⟨i, hi, rfl⟩, Prod.ext hx hy⟩

/-- A pushforward of local words need only be onto the target words.
No inverse is required on the ambient index type. -/
theorem of_push (V : E ≃ₗᵢ[ℂ] E) (σ : ι → κ)
    (hG : G = (Submodule.span ℂ {p | ∃ i, P i ∧ p = (X i, Y i)}).topologicalClosure)
    (hH : H = (Submodule.span ℂ {p | ∃ j, Q j ∧ p = (X' j, Y' j)}).topologicalClosure)
    (hf : ∀ i, P i → Q (σ i)) (hb : ∀ j, Q j → ∃ i, P i ∧ σ i = j)
    (hx : ∀ i, P i → V (X i) = X' (σ i)) (hy : ∀ i, P i → V (Y i) = Y' (σ i)) :
    Transport V G H := by
  refine of_core V hG hH (fun i hi => ⟨σ i, hf i hi, hx i hi, hy i hi⟩) ?_
  intro j hj
  obtain ⟨i, hi, rfl⟩ := hb j hj
  exact ⟨i, hi, hx i hi, hy i hi⟩

end StressTensor.IsingIII.DoubleCone.Graph
end
