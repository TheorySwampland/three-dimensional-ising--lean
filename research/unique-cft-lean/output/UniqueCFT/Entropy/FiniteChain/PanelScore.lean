module

public import UniqueCFT.Entropy.FiniteChain.PanelEntry
import Mathlib.Tactic.Linarith

/-! The score of a matrix unit in the three-row panel is the variational
score of the two sample forms. Compression attains the upper comparison;
single-entry matrices realize every trial for the reverse comparison. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Panel

open Amplification
open scoped Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (r : Panel H)

theorem unit_norm (i j : Fin 3) (h : (r.row j).form 1 = 1) : ‖r.block i j 1 r.vacuum‖ = 1 := by
  have he := r.block_sq i j 1
  rw [star_one, one_mul, h, Complex.one_re] at he
  nlinarith [norm_nonneg (r.block i j 1 r.vacuum)]

theorem unit_score (N : VonNeumannAlgebra H) (i j : Fin 3) {t : ℝ} (ht : 0 < t) :
    (⨆ X : ↥(r.algebra N), 2 * (inner ℂ (r.block i j 1 r.vacuum) (X.val r.vacuum)).re -
      (t * ‖X.val r.vacuum‖ ^ 2 + ‖star X.val r.vacuum‖ ^ 2)) =
    FiniteChain.score N (r.row j).form (r.row i).form t := by
  let f := fun X : ↥(r.algebra N) =>
    2 * (inner ℂ (r.block i j 1 r.vacuum) (X.val r.vacuum)).re -
      (t * ‖X.val r.vacuum‖ ^ 2 + ‖star X.val r.vacuum‖ ^ 2)
  let g := fun a : ↥N => 2 * ((r.row j).form a.val).re -
    (t * ((r.row j).form (star a.val * a.val)).re + ((r.row i).form (a.val * star a.val)).re)
  let liftEntry := fun a : ↥N => (⟨r.block i j a.val, r.block_mem i j a.property⟩ : ↥(r.algebra N))
  have hf (a : ↥N) : f (liftEntry a) = g a := by
    simp only [liftEntry, f, g, r.inner_block, r.block_star, r.block_sq, star_one, one_mul, star_star]
  have hb : BddAbove (Set.range f) := by
    let v := r.block i j 1 r.vacuum
    refine ⟨‖v‖^2/t, ?_⟩
    rintro _ ⟨X, rfl⟩
    let y := X.val r.vacuum
    let z := star X.val r.vacuum
    change 2 * (inner ℂ v y).re - (t * ‖y‖^2 + ‖z‖^2) ≤ _
    have h₁ := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) v y)
    rw [le_div_iff₀ ht]
    nlinarith only [sq_nonneg (‖v‖ - t * ‖y‖), mul_le_mul_of_nonneg_left h₁ ht.le,
      mul_nonneg ht.le (sq_nonneg ‖z‖)]
  have hg : BddAbove (Set.range g) := hb.mono (by
    rintro _ ⟨a, rfl⟩
    exact ⟨liftEntry a, hf a⟩)
  change (⨆ X, f X) = ⨆ a, g a
  refine le_antisymm (ciSup_le fun X => ?_) (ciSup_le fun a => ?_)
  · obtain ⟨a, ha, he⟩ := mem_lift.mp (entry_mem X.property i j)
    apply le_ciSup_of_le hg (⟨a, ha⟩ : ↥N)
    simp only [f, g, r.inner_entry X.property he.symm, star_one, one_mul]
    exact sub_le_sub_left (add_le_add
      (mul_le_mul_of_nonneg_left (r.entry_le X.property he.symm) ht.le)
      (r.entry_star_le X.property he.symm)) _
  · rw [← hf a]
    exact le_ciSup hb _

end UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Panel
end
