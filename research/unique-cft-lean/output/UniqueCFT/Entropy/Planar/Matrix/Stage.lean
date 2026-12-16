module

public import UniqueCFT.Entropy.Planar.Matrix.Recovery

/-! A finite stage of internal approximation. The matrix size is
determined by the number of old columns and the finite binary record.
All entries already belong to the original von Neumann algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.CountableMatrix

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : VonNeumannAlgebra H} (d : CountableMatrix S)

/-- A simultaneous finite matrix system agreeing with the first n
binary tests and the leading n by n corner, on all n leading columns. -/
theorem exists_entries (n : ℕ) [NeZero n] :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (_ : DecidableEq I)
      (u : I → I → Op H),
      (∀ i j, u i j ∈ S) ∧
      (∀ i j, star (u i j) = u j i) ∧
      (∀ i j k l, u i j * u k l = if j = k then u i l else 0) ∧
      (∑ i, u i i = 1) ∧
      ∀ F : VonNeumannAlgebra H, (∀ i j, u i j ∈ F) → d.Resolves n F := by
  classical
  obtain ⟨B, hB, hB', a, ha⟩ := d.exists_atoms n
  exact ⟨B × Fin n, inferInstance, inferInstance, inferInstance,
    a.entry, a.entry_mem, a.entry_star, a.entry_mul, a.entry_total n,
    fun _ => a.resolves ha⟩

end UniqueCFT.Entropy.Planar.CountableMatrix
end
