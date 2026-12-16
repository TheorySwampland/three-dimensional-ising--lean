module

public import UniqueCFT.Analysis.Rigidity.Profile.GridSum
public import UniqueCFT.Analysis.Rigidity.Profile.PointRapid
public import UniqueCFT.Analysis.Rigidity.Profile.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Passing directly from the weighted initial lattice data to the
integral. The pointwise rate is chosen after taking account of the
volume of the growing window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open MeasureTheory

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {b : ℕ} {δ : Gap ι} {C : V ≃L[ℝ] V}
    {f : Grid ι → V} {L : ℝ}

theorem Scheme.window_sum (h : Scheme b δ C f) (hs : Stable δ L)
    (A d p : ℕ) (hd : 0 < d) (B : ℕ → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, 0 < n → ∀ (ε : ℝ) (v : Vector → Point ι)
      (w : Grid (Fin 3) → Grid ι) (g : Vector → ℝ),
      (∀ z, site b n (w z) = v (site b n z)) →
      0 < ε → (b:ℝ)^n ≤ ((b:ℝ)^n * ε)^d → Window δ v g B ε (((b:ℝ)^n)^A) →
      ‖(((b:ℝ)^n)^3)⁻¹ • (∑' z, g (site b n z) • normalized C f n (w z)) -
        ∫ x, g x • kernel b C f (v x)‖ ≤ K / ((b:ℝ)^n)^p := by
  obtain ⟨K,hK,hk⟩ := h.integral hs A d p hd B
  obtain ⟨T,hT,ht⟩ := h.point_rapid A d (A*3+p) hd
  refine ⟨729 * |B 0| * T + K,by positivity,?_⟩
  intro n hn ε v w g hw he hl hg
  have hp := pow_pos (base_pos h.base) n
  have hR := one_le_pow₀ (n := A) (one_le_pow₀ (n := n) (base_one h.base).le)
  let G := fun z => kernel b C f (v (site b n z))
  have hf (z) (hz : g (site b n z) ≠ 0) :
      ‖g (site b n z) • (normalized C f n (w z) - G z)‖ ≤
        |B 0| * (T / ((b:ℝ)^n)^(A*3+p)) := by
    have hb : ‖g (site b n z)‖ ≤ B 0 := by
      simpa only [iteratedDeriv_zero,zero_smul,add_zero,pow_zero,div_one] using
        hg.bound 0 0 (site b n z)
    have hu := (hg.support _ hz).2
    have hv := ht n hn (w z) ε he hl ((hw z).symm ▸ hu.1) ((hw z).symm ▸ hu.2)
    rw [hw] at hv
    rw [norm_smul]
    exact mul_le_mul (hb.trans (le_abs_self _)) hv (norm_nonneg _) (abs_nonneg _)
  have h₁ := grid_error h.base hR (fun x hx => (hg.support x hx).1) (by positivity :
    0 ≤ |B 0| * (T / ((b:ℝ)^n)^(A*3+p))) hf
  rw [add_div]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (h₁.trans_eq ?_) (hk n ε v g he hl hg))
  rw [pow_add,pow_mul]
  field_simp

end UniqueCFT.Rigidity.Profile
end
