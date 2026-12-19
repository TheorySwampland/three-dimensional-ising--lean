module

public import UniqueCFT.Entropy.Planar.Multiplier

/-! Graph commutation for real multipliers on the complex plane space.
The defining equality uses the ambient measure, so changing representatives
on a null set does not change graph commutation. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Multiplier

open MeasureTheory Filter UniqueCFT.Entropy.Planar

variable {α : Type*} {m : MeasurableSpace α} [m₀ : MeasurableSpace α] {μ : Measure α}

abbrev Graph (P : Space m μ →L[ℂ] Space m μ) (q : α → ℝ) : Prop :=
  ∀ x y : Space m μ, y.val =ᵐ[μ] (fun w => q w • x.val w) →
    (P y).val =ᵐ[μ] (fun w => q w • (P x).val w)

variable {P : Space m μ →L[ℂ] Space m μ} {q r : α → ℝ}

theorem Graph.congr (gq : Graph P q) (he : q =ᵐ[μ] r) : Graph P r := by
  intro x y hy
  have hr := gq x y (by
    filter_upwards [hy, he] with w hw hh
    rw [hw, hh])
  filter_upwards [hr, he] with w hw hh
  rw [hw, hh]

theorem Graph.sub_const (gq : Graph P q) (a : ℝ) : Graph P (fun w => q w - a) := by
  intro x y hy
  have hr := gq x (y + (a : ℂ) • x) (by
    filter_upwards [Lp.coeFn_add y.val ((a : ℂ) • x.val),
      Lp.coeFn_smul (a : ℂ) x.val, hy] with w h₁ h₂ h₃
    change (y.val + (a : ℂ) • x.val) w = _
    rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul, ← Complex.real_smul,
      h₃, sub_smul, sub_add_cancel])
  rw [map_add, map_smul] at hr
  filter_upwards [Lp.coeFn_add (P y).val ((a : ℂ) • (P x).val),
    Lp.coeFn_smul (a : ℂ) (P x).val, hr] with w h₁ h₂ h₃
  change ((P y).val + (a : ℂ) • (P x).val) w = _ at h₃
  rw [h₁, Pi.add_apply, h₂, Pi.smul_apply, smul_eq_mul, ← Complex.real_smul] at h₃
  rw [sub_smul]
  exact eq_sub_iff_add_eq.mpr h₃

theorem Graph.op [Fact (m ≤ m₀)] (gq : Graph P q) (hq : RecordBound μ m q) :
    Commute P hq.op := by
  apply operator_ext
  intro x
  exact (gq x (hq.op x) (hq.op_smul x)).trans (hq.op_smul (P x)).symm

end StressTensor.IsingIII.Generation.Multiplier
end
