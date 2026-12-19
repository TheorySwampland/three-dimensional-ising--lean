module

public import StressTensor.IsingIII.Covariance.Template.Mixing.Density
public import StressTensor.IsingIII.Covariance.Template.Mixing.Projection
public import UniqueCFT.Lattice.Mixing.Measure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform costs for a translated finite reading paired against
an arbitrary exterior record. A coordinate mirror gives one extra power. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template.Mixing

open Filter MeasureTheory UniqueCFT.Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.BoxHit (density density_pos)
open scoped Topology
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)

variable {F : SpinConfiguration → ℝ} {S : Finset Site} {j : ℕ}

theorem shifted_mirror {i : Fin 3} (h : ∀ σ, F (σ ∘ siteReflection 0 i) = -F σ)
    (x : Site) (σ : SpinConfiguration) :
    shiftReading x F (σ ∘ siteReflection x i) = -shiftReading x F σ := by
  refine Eq.trans ?_ (h (fun z => σ (z + x)))
  apply congrArg F
  funext z
  simp [siteReflection]

/-- Each fixed reading has one cost sequence, uniform over all translations.
No centering of the reading or of its partner is required. -/
theorem exterior (ν : CriticalState) (lf : SpinLocal S F)
    (ef : ∀ σ, F (fun x => !(σ x)) = F σ)
    (hj : j = 0 ∨ (j = 1 ∧ ∃ i, ∀ σ, F (σ ∘ siteReflection 0 i) = -F σ)) :
    ∃ a : ℕ → ℝ, Tendsto (fun n : ℕ => (n : ℝ) ^ (1 + j) * a n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, 0 ≤ a n ∧ ∀ (x : Site) (W : Finset Site),
        (∀ y ∈ W, n ≤ latticeRadius (y - x)) →
        ∀ H, SpinLocal W H → |spinCov ν (shiftReading x F) H| ≤ a n * spinL1 ν H := by
  let r := S.sup latticeRadius + 1
  have hr : 0 < r := Nat.succ_pos _
  obtain ⟨b, C, _, hc, hu⟩ := exists_measure_exterior ν
  refine ⟨fun n => C * ((r : ℝ) / n) ^ j * (density ν n / density ν r) * spinL1 ν F, ?_, ?_⟩
  · have hl := (density_small ν hr).const_mul (C * (r : ℝ) ^ j * spinL1 ν F)
    rw [mul_zero] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [pow_add, pow_one, div_pow]
    field_simp
  filter_upwards [eventually_ge_atTop (b * r), eventually_gt_atTop (0 : ℕ)] with n hn hn'
  refine ⟨mul_nonneg (mul_nonneg (by positivity)
    (div_nonneg (density_pos ν hn').le (density_pos ν hr).le)) (spinL1_nonneg ν F), ?_⟩
  intro x W hW H lh
  have hs : ∀ y ∈ translate x S, latticeRadius (y - x) ≤ r :=
    fun _ hy => (Finset.le_sup (f := latticeRadius) (mem_translate.mp hy)).trans
      (Nat.le_succ _)
  have hj' : (j : ℝ) = 0 ∨ ((j : ℝ) = 1 ∧
      ∃ i, ∀ σ, shiftReading x F (σ ∘ siteReflection x i) = -shiftReading x F σ) := by
    rcases hj with rfl | ⟨rfl, i, hi⟩
    · exact .inl Nat.cast_zero
    · exact .inr ⟨Nat.cast_one, i, shifted_mirror hi x⟩
  have h := (spin_mixing_iff ν (lf.shift x) lh _).mp
    (hu x r n hr hn _ W hs hW _ H (lf.shift x) lh (fun σ => ef (fun y => σ (y + x))) j hj')
  have he : (∫ σ, |shiftReading x F σ| ∂ν.val.toMeasure) = spinL1 ν F :=
    lf.abs.integral_translate ν x
  rw [he, Real.rpow_natCast] at h
  exact h

end StressTensor.IsingIII.Covariance.Template.Mixing
end
