module

public import UniqueCFT.Conformal.Pressure.Orbit.Support

/-! Read off the physical matrix entry of an amplified algebra trial
and of a commutant trial. The adjoint is read off from the transposed
entry of the same operator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Orbit

open PulseWord.Algebra PulseWord.Algebra.Amplification
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {X : Pair H →L[ℂ] Pair H}

theorem left_extract (Ω ψ : H) (hx : X ∈ algebra 2 M) :
    ∃ a ∈ M, X (source Ω ψ) 0 1 = a ψ ∧ star X (source Ω ψ) 1 0 = star a Ω := by
  obtain ⟨a,ha,ha'⟩ := mem_lift.mp (entry_mem hx 0 1)
  obtain ⟨b,_,hb⟩ := mem_lift.mp (entry_mem hx 0 0)
  obtain ⟨c,_,hc⟩ := mem_lift.mp (entry_mem hx 1 1)
  refine ⟨a,ha,?_,?_⟩
  · rw [source,slot_apply,slot_apply,map_add,PiLp.add_apply,← entry_apply,← entry_apply,
      ← hb,← ha',PiLp.add_apply,diag_apply,diag_apply,put_apply,put_apply,
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0),ite_eq_left rfl,map_zero,zero_add]
  · rw [source,slot_apply,slot_apply,map_add,PiLp.add_apply,← entry_apply,← entry_apply,
      entry_star,entry_star,← ha',← hc,← diag_star,← diag_star,PiLp.add_apply,
      diag_apply,diag_apply,put_apply,put_apply,ite_eq_left rfl,
      ite_eq_right (by decide : (0 : Fin 2) ≠ 1),map_zero,add_zero]

/-- The commutant acts diagonally on the first index and has entries
in the physical commutant on the second index. -/
theorem right_decomposition (hx : X ∈ (algebra 2 M).commutant) :
    ∃ B : Aux 2 H →L[ℂ] Aux 2 H, diag (Fin 2) B = X ∧
      ∀ i j : Fin 2, entry B i j ∈ M.commutant := by
  let B := entry X 0 0
  have hc := VonNeumannAlgebra.mem_commutant_iff.mp hx
  have he : diag (Fin 2) B = X :=
    diag_of_commuting 0 (fun i j => hc _ (left_mem M i j))
  refine ⟨B,he,?_⟩
  intro i j
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro Y hY
  have hm : diag (Fin 2) (diag (Fin 2) Y) ∈ algebra 2 M :=
    le_join_left _ _ (diag_mem _ (diag_mem _ hY))
  have hB : diag (Fin 2) Y * B = B * diag (Fin 2) Y := by
    unfold B
    rw [← Amplification.left,← Amplification.right,hc _ hm]
  rw [← Amplification.left,← Amplification.right,hB]

theorem right_extract (Ω ψ : H) (hx : X ∈ (algebra 2 M).commutant) :
    ∃ a ∈ M.commutant, X (source Ω ψ) 1 0 = a ψ ∧
      star X (source Ω ψ) 0 1 = star a Ω := by
  obtain ⟨B,he,hB⟩ := right_decomposition hx
  refine ⟨_,hB 0 1,?_,?_⟩
  · rw [← he,diag_apply,source,slot_apply,slot_apply,PiLp.add_apply,put_apply,put_apply,
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0),ite_eq_left rfl,zero_add,entry_apply]
  · rw [← he,← diag_star,diag_apply,source,slot_apply,slot_apply,PiLp.add_apply,
      put_apply,put_apply,ite_eq_left rfl,ite_eq_right (by decide : (0 : Fin 2) ≠ 1),
      add_zero,← entry_apply,entry_star]

end UniqueCFT.Entropy.Pressure.Orbit
end
