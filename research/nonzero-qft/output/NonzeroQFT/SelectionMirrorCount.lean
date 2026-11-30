module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A lower bound for the number of lattice points with prescribed coordinate parities. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- A cube of side length `r / 8` in the positive orthant contains at least
`r^3 / 32768` sites whose coordinates have the parities of `u`. -/
theorem exists_parity_cube {r : ℕ} (hr : 32 ≤ r) (u : Site)
    (hu : ∀ i, ((r / 8 : ℕ) : ℤ) ≤ u i) :
    ∃ A : Finset Site, (r : ℝ)^3 / 32768 ≤ (A.card : ℝ) ∧ A ⊆ box r ∧
      ∀ y ∈ A, ∀ i, 0 ≤ y i ∧ y i ≤ u i ∧ (u i - y i) % 2 = 0 := by
  let e : (Fin 3 → Fin (r / 16)) ↪ Site :=
    ⟨fun t i => 2 * (t i).val + u i % 2, by
      intro s t h
      funext i
      apply Fin.ext
      have hi : 2 * ((s i).val : ℤ) + u i % 2 = 2 * ((t i).val : ℤ) + u i % 2 :=
        congrFun h i
      omega⟩
  let A := Finset.univ.map e
  have hcoord (t : Fin 3 → Fin (r / 16)) (i : Fin 3) :
      0 ≤ e t i ∧ e t i ≤ ((r / 8 : ℕ) : ℤ) ∧ (u i - e t i) % 2 = 0 := by
    have ht := (t i).isLt
    change 0 ≤ 2 * ((t i).val : ℤ) + u i % 2 ∧
      2 * ((t i).val : ℤ) + u i % 2 ≤ ((r / 8 : ℕ) : ℤ) ∧
      (u i - (2 * ((t i).val : ℤ) + u i % 2)) % 2 = 0
    omega
  refine ⟨A, ?_, ?_, ?_⟩
  · have hc : A.card = (r / 16) ^ 3 := by simp [A]
    have hsize : r ≤ 32 * (r / 16) := by omega
    have hsize' : (r : ℝ) ≤ 32 * ((r / 16 : ℕ) : ℝ) := by exact_mod_cast hsize
    have hk : (r : ℝ) / 32 ≤ ((r / 16 : ℕ) : ℝ) := by linarith
    rw [hc, Nat.cast_pow]
    simpa only [div_pow, show (32 : ℝ) ^ 3 = 32768 by norm_num] using
      pow_le_pow_left₀ (by positivity) hk 3
  · intro y hy
    obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hy
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_Icc.mpr
    obtain ⟨hlo, hhi, _⟩ := hcoord t i
    exact ⟨(neg_nonpos.mpr (Int.natCast_nonneg r)).trans hlo,
      hhi.trans (by exact_mod_cast Nat.div_le_self r 8)⟩
  · intro y hy i
    obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨hlo, hhi, hmod⟩ := hcoord t i
    exact ⟨hlo, hhi.trans (hu i), hmod⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
