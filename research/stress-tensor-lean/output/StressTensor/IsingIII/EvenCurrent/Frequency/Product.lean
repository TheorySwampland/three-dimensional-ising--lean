module

public import StressTensor.Separation.Angular
import Mathlib.Tactic.Ring

/-! A product of three-term trigonometric polynomials has a unique
contribution to its highest possible positive frequency. An integer
offset keeps track of the characters already selected. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open StressTensor.Separation

variable {ι : Type*} (f : ι → ℝ → ℂ) (a : ι → ℂ)
    (h : ∀ i, ∃ b c : ℂ, ∀ t, f i t = a i * wave 1 t + b * wave (-1) t + c)
include h

private theorem extract_shifted (s : Finset ι) (k n : ℤ) (hn : k + s.card ≤ n) :
    extract n (fun t => wave k t * ∏ i ∈ s, f i t) =
      if k + s.card = n then ∏ i ∈ s, a i else 0 := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨b, c, he⟩ := h i
    have hm : (fun t => wave k t * ∏ j ∈ insert i s, f j t) =
        a i • (fun t => wave (k + 1) t * ∏ j ∈ s, f j t) +
        b • (fun t => wave (k + -1) t * ∏ j ∈ s, f j t) +
        c • (fun t => wave k t * ∏ j ∈ s, f j t) := by
      funext t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_insert hi, he, wave_add]
      ring
    rw [Finset.card_insert_of_notMem hi] at hn
    rw [hm, map_add, map_add, map_smul, map_smul, map_smul,
      ih (k + 1) (by omega), ih (k + -1) (by omega), ih k (by omega),
      Finset.card_insert_of_notMem hi, Finset.prod_insert hi]
    simp only [smul_eq_mul]
    split_ifs <;> first | omega | simp

/-- At the maximal frequency every factor must supply its positive mode. -/
theorem extract_top_product (s : Finset ι) :
    extract s.card (fun t => ∏ i ∈ s, f i t) = ∏ i ∈ s, a i := by
  simpa using extract_shifted f a h s 0 s.card (by simp)

end StressTensor.IsingIII.EvenCurrent
end
