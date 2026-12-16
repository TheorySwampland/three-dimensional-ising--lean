module

public import UniqueCFT.Analysis.Rigidity.Profile.ExteriorFamily
public import UniqueCFT.Analysis.Rigidity.Ward.OrderBound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Along arbitrary subsequences of geometric meshes, the whole finite
family of integration errors tends to zero. The order of each
generalized shift eigenvector may depend on the level. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open MeasureTheory Filter
open scoped Topology

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {V : τ → Type*} [∀ e, NormedAddCommGroup (V e)] [∀ e, NormedSpace ℝ (V e)]
    [∀ e, CompleteSpace (V e)] {b d A : ℕ} {χ ζ : Vector → ℝ} {r s : ℝ}
    {C : ∀ e, V e ≃L[ℝ] V e} {f : ∀ e, Grid (Option ι × Fin 3) → V e}
    {D : Finset τ} {c M : τ → ℝ} {L : ∀ e, ℕ → V e →L[ℝ] ℝ}
    {y : ℕ → Grid (ι × Fin 3)} {ε N : ℕ → ℝ} {k : ℕ → ℕ}

theorem linear_error {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {u : ℕ → W →L[ℝ] ℝ} {p : ℝ} {m : ℕ} {q : ℝ}
    (hb : 2 ≤ b) (ha : 0 < A) (hk : Tendsto k atTop atTop)
    (hp : 0 < p) (hq : |q| ≤ 1) (hu : Ward.Order q m (fun j => ((b:ℝ)^j)^3 • u j))
    (K J : ℝ) :
    Tendsto (fun n =>
      let H := (b:ℝ)^(k n)
      H^3 * ‖u (k n)‖ * (K/H^1 + J/(H^A)^p)) atTop (𝓝 0) := by
  have h₁ := (hu.negligible hq (base_one hb) zero_lt_one).comp hk
  have h₂ := (hu.negligible hq (base_one hb) (mul_pos (Nat.cast_pos.mpr ha) hp)).comp hk
  simp only [Real.rpow_one] at h₁
  simp only [Real.rpow_natCast_mul (pow_nonneg (base_pos hb).le _)] at h₂
  have hs := (h₁.mul_const K).add (h₂.mul_const J)
  rw [zero_mul,zero_mul,zero_add] at hs
  refine hs.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  ring

/-- The common window at any fixed positive integral power of the mesh. -/
theorem exterior_window (hχ : Cutoff χ r) (hb : 2 ≤ b) (ha : 0 < A)
    (hk : Tendsto k atTop atTop) (s : ℝ)
    (hp : ∀ᶠ n in atTop,
      let x := site b (k n) (y n)
      let H := (b:ℝ)^(k n)
      0 < ε n ∧ H ≤ (H*ε n)^d ∧ ‖x‖ + r*ε n ≤ H ∧
      (r+1)*ε n ≤ (separation ι).val x) :
    ∀ᶠ n in atTop,
      let x := site b (k n) (y n)
      let H := (b:ℝ)^(k n)
      let S := H^A
      0 < k n ∧ 1 ≤ H ∧ ‖x‖ ≤ H ∧ 1 ≤ H*S ∧ 0 < ε n ∧ ε n ≤ S ∧ H ≤ (H*ε n)^d ∧
      s*S ≤ H^(A+1) ∧ ‖x‖ + r*ε n ≤ S ∧ (r+1)*ε n ≤ (separation ι).val x := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (base_one hb)).comp hk
  filter_upwards [hp,hk.eventually (eventually_gt_atTop 0),ht.eventually (eventually_ge_atTop s)]
    with n hn hkn hsn
  obtain ⟨hε,hw,hx,hv⟩ := hn
  have hH := one_le_pow₀ (base_one hb).le (n := k n)
  have h₁ := one_le_pow₀ hH (n := A)
  have h₂ := pow_le_pow_right₀ hH ha
  rw [pow_one] at h₂
  have h₃ := le_mul_of_one_le_left hε.le hχ.radius
  refine ⟨hkn,hH,(le_add_of_nonneg_right (hε.le.trans h₃)).trans hx,one_le_mul_of_one_le_of_one_le hH h₁,
    hε,h₃.trans ((le_add_of_nonneg_left (norm_nonneg _)).trans (hx.trans h₂)),hw,?_,hx.trans h₂,hv⟩
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right hsn (zero_le_one.trans h₁)

end UniqueCFT.Rigidity.Profile
end
