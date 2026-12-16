module

public import UniqueCFT.Lattice.Report.Arc.Row
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A rapidly summable tail of row differences controls every
exterior at the starting scale. All later rows may be tested with
one fixed exterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Filter Null
open scoped Classical Topology

variable {Y : Type} {C t : ℝ} {j p : ℕ} {F : Row Y} {f : (Site → Y) → ℝ}
    {x e₀ : Site → Y}

theorem row_tail (e : Site → Y)
    (hl : Tendsto (fun k => F k x e₀ f) atTop (𝓝 t))
    (h : ∀ k ≥ j, ∀ a b, (1+(k:ℝ))^(p+2) * |F (k+1) x a f - F k x b f| ≤ C) :
    (1+(j:ℝ))^p * |F j x e f - t| ≤ C * ∑' n, spare n := by
  let y := fun n : ℕ => if n = 0 then e else e₀
  let u := fun n => F (j+n) x (y n) f
  have hu : Tendsto u atTop (𝓝 t) := by
    refine (hl.comp (tendsto_add_atTop_nat j)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [u,y,Function.comp_apply,ite_eq_right hn.ne',Nat.add_comm n j]
  have hw (n : ℕ) : (1+(n:ℝ))^(0+2) * ((1+(j:ℝ))^p * |u (n+1)-u n|) ≤ C := by
    have h₁ : (1+(j:ℝ))^p ≤ (1+((j+n:ℕ):ℝ))^p :=
      pow_le_pow_left₀ (by positivity)
        (add_le_add_right (Nat.cast_le.mpr (Nat.le_add_right j n)) _) _
    have h₂ : (1+(n:ℝ))^2 ≤ (1+((j+n:ℕ):ℝ))^2 :=
      pow_le_pow_left₀ (by positivity)
        (add_le_add_right (Nat.cast_le.mpr (Nat.le_add_left n j)) _) _
    have hh := h (j+n) (Nat.le_add_right j n) (y (n+1)) (y n)
    rw [pow_add] at hh
    unfold u
    rw [← Nat.add_assoc j n 1,mul_left_comm,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by positivity))
      (abs_nonneg _)).trans hh
  simpa only [pow_zero,one_mul,u,y,Nat.add_zero,ite_true] using
    power_tail (p := 0) (D := (1+(j:ℝ))^p) (by positivity) hw hu 0

def rowValue (a : Y) (F : Row Y) (f : ↥(localized Y)) (x : Site → Y) :=
  limUnder atTop fun j => F j x (fun _ => a) f.val

end UniqueCFT.Report.Arc
end
