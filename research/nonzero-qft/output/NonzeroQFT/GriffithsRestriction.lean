module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Lattice

/-! Summation of a finite spin observable pulled back along a lattice-site embedding. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open scoped BigOperators

/-- Summing a restricted spin observable introduces the same positive multiplicity
for every spin assignment on the embedded sites. -/
theorem sum_pullbackSpinConfig {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (embed : V ↪ W) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : (V → Bool) → ℝ,
      (∑ σ : (W → Bool), f (σ ∘ embed)) = c * ∑ τ : (V → Bool), f τ := by
  classical
  let Extra := {v : W // v ∉ Set.range embed} → Bool
  let _ : Fintype Extra := Fintype.ofFinite _
  let _ : Nonempty Extra := ⟨fun _ => false⟩
  let rangeEquiv := Equiv.ofInjective embed embed.injective
  let split : (W → Bool) ≃ (V → Bool) × Extra :=
    (Equiv.piEquivPiSubtypeProd (· ∈ Set.range embed) (fun _ => Bool)).trans
      (Equiv.prodCongr (Equiv.arrowCongr rangeEquiv.symm (Equiv.refl Bool)) (Equiv.refl Extra))
  have hsplit (σ : (W → Bool)) : (split σ).1 = σ ∘ embed := rfl
  refine ⟨Fintype.card Extra, Nat.cast_pos.mpr Fintype.card_pos, ?_⟩
  intro f
  calc
    _ = ∑ p : (V → Bool) × Extra, f p.1 :=
      Fintype.sum_equiv split _ _ (fun σ => by rw [hsplit])
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

/-- Pulling a box observable back to a larger box multiplies its configuration sum by
one common positive factor, the number of spin assignments outside the embedded sites. -/
theorem sum_pullbackBoxConfig {r R : ℕ} (embed : ↥(box r) ↪ ↥(box R)) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : BoxConfig r → ℝ,
      (∑ σ : BoxConfig R, f (σ ∘ embed)) = c * ∑ τ : BoxConfig r, f τ :=
  sum_pullbackSpinConfig embed

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
