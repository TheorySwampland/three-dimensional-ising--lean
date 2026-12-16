module

public import UniqueCFT.Lattice.Fusion.Leg.Response
import IsingI.Harnack.Cut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Summing mirror steps against a normalized remote source. The
bound is uniform in the reading and its normalizing mass. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Mixing MeasureTheory IsingI.BoxHit

private theorem shrink_box (ν : CriticalState) {m r : ℕ} (hr : 0 < r)
    (hl : r ≤ m) (hu : m ≤ 8*r) : density ν r ≤ 512 * density ν m := by
  have hm := hr.trans_le hl
  have hsub : box r ⊆ box m := fun _ hy =>
    mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hy).trans hl)
  have hχ : boxSusceptibility ν r ≤ boxSusceptibility ν m :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => ν.spinCorrelation_nonneg y
  have hc : (m:ℝ) ≤ 8 * (r:ℝ) := by exact_mod_cast hu
  have ht : (m:ℝ)^3 ≤ 512 * (r:ℝ)^3 := by
    refine (pow_le_pow_left₀ (by positivity) hc 3).trans_eq ?_
    ring
  rw [density,density,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul hχ ht (by positivity)
    (Finset.sum_nonneg fun i _ => ν.spinCorrelation_nonneg i)).trans_eq (by ring)

private theorem step_scale (ν : CriticalState) {m r : ℕ} (hr : 0 < r)
    (hl : r ≤ m) (hu : m ≤ 8*r) {C : ℝ} (hC : 0 < C) :
    C * (1 / r) * Real.sqrt (density ν r / density ν 1) / Real.sqrt (density ν m) ≤
      C * 8 * Real.sqrt (512 / density ν 1) / m := by
  have hm := hr.trans_le hl
  have h₁ := density_pos ν (show 0 < 1 by decide)
  have h₂ := density_pos ν hm
  have hg : Real.sqrt (density ν r / density ν 1) ≤
      Real.sqrt (512 / density ν 1) * Real.sqrt (density ν m) := by
    rw [← Real.sqrt_mul (by positivity),div_mul_eq_mul_div]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (shrink_box ν hr hl hu) h₁.le)
  apply (div_le_iff₀ (Real.sqrt_pos.mpr h₂)).mpr
  refine (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ C * (1/r))).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hp : (m:ℝ) ≤ 8 * (r:ℝ) := by exact_mod_cast hu
  field_simp
  exact hp.trans_eq (mul_comm ..)

/-- An arbitrary signed outer reading is permitted. Its normalization
must dominate its mean absolute value. -/
theorem response_at_origin (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ {m : ℕ}, b ≤ m →
      ∀ {T : Finset Site} {H : SpinConfiguration → ℝ}, SpinLocal T H →
        (∀ w ∈ T, m ≤ 2 * latticeRadius w) →
          ∀ {a : ℝ}, 0 < a → (∫ σ, |H σ| ∂ν.val.toMeasure) ≤ a →
            ∀ z : Site, (∀ i, z i % 2 = 0) → 8*latticeRadius z ≤ m →
              |spinResponse ν H a z / Real.sqrt (density ν m) -
                spinResponse ν H a 0 / Real.sqrt (density ν m)| ≤
                  C * ((latticeRadius z:ℝ) / m) := by
  obtain ⟨b,C,hb,hC,h⟩ := response_mirror_step ν
  let A := C * 8 * Real.sqrt (512 / density ν 1)
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨4*b,max 1 (3*A),le_max_left ..,?_⟩
  intro m hm T H hH hT a ha hab z he hz
  let r := m / 4
  have hr : b ≤ r := by unfold r; omega
  have hstep : C * (1 / r) * Real.sqrt (density ν r / density ν 1) /
      Real.sqrt (density ν m) ≤ A / m :=
    step_scale ν (by omega) (by unfold r; omega) (by unfold r; omega) hC
  have hh : 0 < m := by omega
  let F := fun z => spinResponse ν H a z / Real.sqrt (density ν m)
  have hu (x y o : Site) (i : Fin 3) (ho : latticeRadius o ≤ latticeRadius z)
      (hs : MirrorStep x y o i) : |F x - F y| ≤ A / m := by
    have ht (w : Site) (hw : w ∈ T) : r ≤ latticeRadius (w-o) := by
      have hw' := hT w hw
      have hh' := IsingI.Harnack.radius_triangle w o 0
      rw [sub_zero,sub_zero] at hh'
      unfold r
      omega
    unfold F
    rw [← sub_div,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_div_of_nonneg_right (h hr hs hH ht ha hab) (Real.sqrt_nonneg _)).trans hstep
  apply (mirror_walk (by positivity : 0 ≤ A / m) z he hu).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 (3*A)) (by positivity))
  exact le_of_eq (by ring)

end UniqueCFT.Fusion
end
