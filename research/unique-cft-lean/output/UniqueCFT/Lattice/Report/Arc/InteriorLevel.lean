module

public import UniqueCFT.Lattice.Report.Arc.Far.InteriorRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare the shifted observation scale with a shifted interior
scale. The quotient by d+1 is taken on the lattice, before passing
to logarithmic time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open Filter

theorem level_comparison (d i j : ℕ) :
    ∀ᶠ k : ℕ in atTop,
      1 ≤ k/(d+1)+i ∧ k+i+j ≤ (k/(d+1)+i)*(4*(d+1)) := by
  filter_upwards [eventually_ge_atTop (d+1),eventually_ge_atTop (i+j)] with k hk he
  have hq : 1 ≤ k/(d+1) := (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mpr (by simpa using hk)
  have hu : k < (k/(d+1)+1)*(d+1) :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos d)).mp (Nat.lt_succ_self _)
  have ht := Nat.mul_le_mul_right (d+1) (show k/(d+1)+1 ≤ 2*(k/(d+1)+i) by omega)
  refine ⟨by omega,?_⟩
  rw [show (k/(d+1)+i)*(4*(d+1)) = 2*(2*(k/(d+1)+i)*(d+1)) by ring]
  omega

theorem log_comparison {τ : ℝ} (ht : 0 < τ) (d i j : ℕ) :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ k : ℕ in atTop,
      (↑(k+i+j) : ℝ)*α ≤ (↑(k/(d+1)+i) : ℝ)*τ := by
  let L := 4*(d+1)
  have hL : 0 < (L : ℝ) := by unfold L; positivity
  refine ⟨τ / L,div_pos ht hL,?_⟩
  filter_upwards [level_comparison d i j] with k hk
  have hn : (↑(k+i+j) : ℝ) ≤ (↑(k/(d+1)+i) : ℝ)*(L:ℝ) := by
    exact_mod_cast hk.2
  rw [←mul_div_assoc,div_le_iff₀ hL,mul_right_comm _ τ]
  exact mul_le_mul_of_nonneg_right hn ht.le

end UniqueCFT.Report.Arc.Far
end
