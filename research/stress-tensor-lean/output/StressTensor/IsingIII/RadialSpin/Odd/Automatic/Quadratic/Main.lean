module

public import StressTensor.IsingIII.RadialSpin.Odd.Automatic.Quadratic.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! In three dimensions, the two trace identities and the cubic
constraint with a repeated index determine all the coefficients. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Automatic

open QFTInfra.Foundation UniqueCFT UniqueCFT.Radial

namespace Quadratic

private theorem third_zero (u : Fin 3 → ℝ) (hu : ∑ a, u a = 0)
    {i j : Fin 3} (hij : i ≠ j) (hi : u i = 0) (hj : u j = 0) (k : Fin 3) :
    u k = 0 := by
  by_cases hki : k = i
  · exact hki.symm ▸ hi
  by_cases hkj : k = j
  · exact hkj.symm ▸ hj
  rw [Finset.sum_eq_single k] at hu
  · exact hu
  · intro l _ hl
    rcases (show l = i ∨ l = j by omega) with rfl | rfl <;> assumption
  · simp

private theorem symmetric_zero (A : Fin 3 → Fin 3 → ℝ)
    (hs : ∀ i j, A i j = A j i) (ht : ∀ i, ∑ k, A i k = 0)
    (hd : ∀ i, A i i = 0) (i j : Fin 3) : A i j = 0 := by
  have h₀ := ht 0
  have h₁ := ht 1
  have h₂ := ht 2
  simp only [Fin.sum_univ_three, hd, hs 1 0, hs 2 0, hs 2 1] at h₀ h₁ h₂
  have split (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases split i with rfl | rfl | rfl <;> rcases split j with rfl | rfl | rfl <;>
    linarith only [h₀, h₁, h₂, hd 0, hd 1, hd 2, hs 1 0, hs 2 0, hs 2 1]

theorem coeff_zero (B : Form) (hb : ∀ i j x y, B i j x y = B i j y x)
    (hs : ∀ i j x, B i j x x = B j i x x)
    (ht : ∀ x, (∑ i, B i i x x) = 0)
    (hd : ∀ x j, sqLength x * (∑ i, B i j (axis i) x) = 2 * ∑ i, x i * B i j x x)
    (i j k l : Fin 3) : coeff B i j k l = 0 := by
  have hr := repeated B hb hs ht hd
  have hf := coeff_symm B hb hs
  have hg (p q a b) : coeff B p q a b = coeff B p q b a := hb p q _ _
  have h₃ (p q) : coeff B p q p p = 0 := by linarith only [hr p q p]
  have h₂ (p q) : coeff B p p q q = coeff B q q p p := by
    linarith only [hr p p q, hr q q p, hf q p p q, hg p q p q]
  have hdiag (p q a) : coeff B p q a a = 0 := by
    by_cases hpq : p = q
    · subst q
      exact symmetric_zero (fun u v => coeff B u u v v) h₂
        (fun u => trace_right B hb hs ht hd u u) (fun u => h₃ u u) p a
    exact third_zero (fun u => coeff B p q u u) (trace_right B hb hs ht hd p q)
      hpq (h₃ p q) ((hf p q q q).trans (h₃ q p)) a
  have hm (p q a) : coeff B p q a p = 0 := by
    linarith only [hr a q p, hdiag a q p]
  have hmix (p q a b) (he : p = a ∨ p = b) : coeff B p q a b = 0 := by
    rcases he with rfl | rfl
    · exact (hg _ _ _ _).trans (hm _ _ _)
    · exact hm _ _ _
  by_cases hkl : k = l
  · subst l
    exact hdiag i j k
  by_cases hij : i = j
  · subst j
    exact third_zero (fun u => coeff B u u k l) (coeff_trace B hb ht k l) hkl
      (hmix k k k l (.inl rfl)) (hm l l k) i
  rcases (show (i = k ∨ i = l) ∨ (j = k ∨ j = l) by omega) with hi | hj
  · exact hmix i j k l hi
  · exact (hf i j k l).trans (hmix j i k l hj)

end Quadratic

/-- A symmetric trace-free quadratic tensor satisfying the equation
obtained by Kelvin inversion of the conserved pairing must vanish. -/
theorem quadratic_zero (B : Fin 3 → Fin 3 → Point 2 →ₗ[ℝ] Point 2 →ₗ[ℝ] ℝ)
    (hb : ∀ i j x y, B i j x y = B i j y x)
    (hs : ∀ i j x, B i j x x = B j i x x)
    (ht : ∀ x, (∑ i, B i i x x) = 0)
    (hd : ∀ x j, sqLength x * (∑ i, B i j (axis i) x) = 2 * ∑ i, x i * B i j x x) :
    ∀ i j x, B i j x x = 0 := by
  intro i j x
  have h (k l) : B i j (axis k) (axis l) = 0 := Quadratic.coeff_zero B hb hs ht hd i j k l
  have he : x = x 0 • axis 0 + x 1 • axis 1 + x 2 • axis 2 := by
    ext k
    fin_cases k <;> simp [axis]
  rw [he]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h, smul_zero,
    add_zero]

end StressTensor.IsingIII.RadialSpin.Odd.Automatic
end
