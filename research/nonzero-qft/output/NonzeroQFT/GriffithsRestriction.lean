module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Lattice

/-! Summation of a finite spin observable pulled back along a lattice-site embedding. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open scoped BigOperators

/-- Pulling a box observable back to a larger box multiplies its configuration sum by
one common positive factor, the number of spin assignments outside the embedded sites. -/
theorem sum_pullbackBoxConfig {r R : ℕ} (embed : ↥(box r) ↪ ↥(box R)) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : BoxConfig r → ℝ,
      (∑ σ : BoxConfig R, f (σ ∘ embed)) = c * ∑ τ : BoxConfig r, f τ := by
  classical
  let Extra := {v : ↥(box R) // v ∉ Set.range embed} → Bool
  let _ : Fintype Extra := Fintype.ofFinite _
  let _ : Nonempty Extra := ⟨fun _ => false⟩
  let rangeEquiv := Equiv.ofInjective embed embed.injective
  let split : BoxConfig R ≃ BoxConfig r × Extra :=
    (Equiv.piEquivPiSubtypeProd (· ∈ Set.range embed) (fun _ => Bool)).trans
      (Equiv.prodCongr (Equiv.arrowCongr rangeEquiv.symm (Equiv.refl Bool)) (Equiv.refl Extra))
  have hsplit (σ : BoxConfig R) : (split σ).1 = σ ∘ embed := rfl
  refine ⟨Fintype.card Extra, Nat.cast_pos.mpr Fintype.card_pos, ?_⟩
  intro f
  calc
    _ = ∑ p : BoxConfig r × Extra, f p.1 :=
      Fintype.sum_equiv split _ _ (fun σ => by rw [hsplit])
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
