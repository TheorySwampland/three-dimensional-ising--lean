module

public import UniqueCFT.Lattice.Mirror.Restore
public import UniqueCFT.Lattice.Mixing.Odd

/-! A mirror-odd reading needs a disagreement crossing. If it is also
spin-flip even, a separate agreement crossing is necessary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

open Mixing

variable (M : FoldedGraph V E)

private theorem sector_bound (hm : Splits M) (F : (V → Bool) → ℝ) (p : Finset V → ℝ)
    (h : ∀ S ⊆ M.side, |spinAvg (fun σ => spinAvg (fun τ =>
      weight (doubled M.half) (S ∪ M.plane) σ * weight (doubled M.half) (M.side \ S) τ *
      F (restore M S σ τ)))| ≤ typeMass M S * p S) :
    |spinAvg (fun σ => weight M.full Finset.univ σ * F σ)| ≤ M.vacuum * sectorAvg M p := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 ^ M.side.card by positivity)
  rw [← abs_of_pos (show (0 : ℝ) < 2 ^ M.side.card by positivity)]
  rw [← abs_mul, ← sector_expansion M hm F,
    abs_of_pos (show (0 : ℝ) < 2 ^ M.side.card by positivity), ← mul_assoc,
    ← sectorMass_eq M hm, sectorAvg, mul_div_cancel₀ _ (sectorMass_pos M).ne']
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun S hs => h S (Finset.mem_powerset.mp hs))

variable {U W : Finset V} {F H : (V → Bool) → ℝ}

/-- No spin-flip parity is needed for a single disagreement crossing. -/
theorem odd_bound (hm : Splits M) (hu : U ⊆ M.front) (hw : W ⊆ M.front)
    (hf : ∀ σ, |F σ| ≤ 1) (hh : ∀ σ, |H σ| ≤ 1)
    (lf : Reads (reflectBoth M U) F) (lh : Reads (reflectBoth M W) H)
    (ho : ∀ σ, F (σ ∘ M.flip) = -F σ) :
    |spinAvg (fun σ => weight M.full Finset.univ σ * (F σ * H σ))| ≤
      M.vacuum * disagree M U W := by
  apply sector_bound M hm (fun σ => F σ * H σ) (disagreeAt M U W)
  intro S _
  simp only [weight_eq, typeMass, disagreeAt, partition]
  exact fk_odd_right (doubled M.half) (doubled M.half) _ _ U W
    (fun σ τ => F (restore M S σ τ)) (fun σ τ => H (restore M S σ τ))
    (fun _ _ => hf _) (fun _ _ => hh _) (restore_local M hu lf S) (restore_local M hw lh S)
    (fun σ τ => by rw [restore_reverse_right, ho])

/-- The simultaneous crossing is bounded by a product via the FKG
inequality for the choice of agreement sites. -/
theorem even_odd_bound (hm : Splits M) (hu : U ⊆ M.front) (hw : W ⊆ M.front)
    (hf : ∀ σ, |F σ| ≤ 1) (hh : ∀ σ, |H σ| ≤ 1)
    (lf : Reads (reflectBoth M U) F) (lh : Reads (reflectBoth M W) H)
    (ho : ∀ σ, F (σ ∘ M.flip) = -F σ) (he : ∀ σ, F (fun x => !(σ x)) = F σ) :
    |spinAvg (fun σ => weight M.full Finset.univ σ * (F σ * H σ))| ≤
      M.vacuum * (agree M U W * disagree M U W) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (crossing_product M U W U W) M.vacuum_pos.le)
  apply sector_bound M hm (fun σ => F σ * H σ)
    (fun S => agreeAt M U W S * disagreeAt M U W S)
  intro S _
  simp only [weight_eq, typeMass, agreeAt, disagreeAt, partition]
  exact fk_odd_pair (doubled M.half) (doubled M.half) _ _ U W
    (fun σ τ => F (restore M S σ τ)) (fun σ τ => H (restore M S σ τ))
    (fun _ _ => hf _) (fun _ _ => hh _) (restore_local M hu lf S) (restore_local M hw lh S)
    (fun σ τ => by
      rw [restore_reverse_left]
      exact (he (restore M S σ τ ∘ M.flip)).trans (ho _))
    (fun σ τ => by rw [restore_reverse_right, ho])

end UniqueCFT.Mirror
end
