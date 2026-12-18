module

public import StressTensor.Experiment.Perturb.Cell
import Mathlib.Tactic.Ring

/-! Simultaneously translating the two sides of the actual, noise-
integrated affine experiment. The mesh limit is taken at a fixed
positive physical width. No separation of test supports is assumed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Experiment.Perturb

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Observation (L2Bound)
open UniqueCFT.Mixing (shiftReading)
open StressTensor.Contact (coarseSide physicalBox)
open scoped Topology

variable {ν : CriticalState} {μ : FieldLaw} {z : ℝ → NormalizationFactor}
    {m : ℕ} {h R M B C a : ℝ} {A : Tensor} {s : ℕ}
    {f : Fin m → RealTest} {ρ : RealTest}

theorem grid_bound (ha : 0 < a) (ha' : a ≤ 1) (hR : 0 ≤ R)
    (hF : ∀ o : Site, L2Bound ν.val.toMeasure (shiftReading o (Affine.fixed ν s M A)) (a^3*C))
    (hV : L2Bound ν.val.toMeasure (Unit.magnetic z f a⁻¹) B) (hC : 0 ≤ C)
    {d : Point 2} (hs : ∀ x, R < ‖x‖ → shift d ρ x = 0 ∧ ρ x = 0) :
    |raw ν z (fun x => shift d ρ x • A) (fun i => shift d (f i)) s M a -
      raw ν z (fun x => ρ x • A) f s M a| ≤ (2*R+1)^3 * C * allowance ν z ρ f d B a := by
  rw [raw_sum ν z A _ s M ha (fun x hx => (hs x hx).1),
    raw_sum ν z A _ s M ha (fun x hx => (hs x hx).2), ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun o _ => cell_change ha (latticePoint a o) d ρ (hF o) hV)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Agreement.physical_box_volume ha ha' hR) hC)
    (allowance_nonneg hV.nonneg)

/-- The same statement with any moving crop that is eventually at least four. -/
theorem raw_shift_moving (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hA : Affine.MassBound ν A) (hρ : HasCompactSupport ⇑ρ)
    (hf : IsCompactFamily f) (hh : 0 < h)
    {M : ℝ → ℝ} (hM : ∀ᶠ a in 𝓝[>] (0:ℝ), 4 ≤ M a)
    {d : ℝ → Point 2} (hd : Tendsto d (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun a =>
      raw ν z (fun x => shift (d a) ρ x • A) (fun i => shift (d a) (f i))
        (coarseSide h a⁻¹) (M a) a -
      raw ν z (fun x => ρ x • A) f (coarseSide h a⁻¹) (M a) a)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨R, hR, hs⟩ := shift_support hρ
  obtain ⟨B, _, hV⟩ := magnetic_cost hl f
  obtain ⟨C, hC, hF⟩ := coarse_cost hA hh
  have ht := (allowance_tendsto hl hf hd ρ B).const_mul ((2*R+1)^3 * C)
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [self_mem_nhdsWithin, hM, hF, hV,
    hd.norm.eventually_le_const (by simp : ‖(0 : Point 2)‖ < 1),
    (eventually_lt_nhds zero_lt_one).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)]
    with a ha hm hf' hv hda ha'
  rw [Real.norm_eq_abs]
  exact grid_bound ha ha'.le hR.le (hf' _ hm) hv hC (hs _ hda)

/-- Stability of the actual scalar stress experiment under synchronized
translations of the compact stress and all magnetic probes. -/
theorem raw_shift (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hA : Affine.MassBound ν A) (hρ : HasCompactSupport ⇑ρ)
    (hf : IsCompactFamily f) (hh : 0 < h) (hM : 4 ≤ M)
    {d : ℝ → Point 2} (hd : Tendsto d (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun a =>
      raw ν z (fun x => shift (d a) ρ x • A) (fun i => shift (d a) (f i))
        (coarseSide h a⁻¹) M a -
      raw ν z (fun x => ρ x • A) f (coarseSide h a⁻¹) M a)
      (𝓝[>] 0) (𝓝 0) :=
  raw_shift_moving hl hA hρ hf hh (M := fun _ => M) (.of_forall fun _ => hM) hd

end StressTensor.Experiment.Perturb
end
