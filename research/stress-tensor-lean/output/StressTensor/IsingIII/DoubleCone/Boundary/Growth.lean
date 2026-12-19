module

public import StressTensor.IsingIII.DoubleCone.Boundary.Basic
public import StressTensor.IsingIII.DoubleCone.Boundary.Power
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Passing the uniform height growth estimate through the pairing.
Only the amplitude and its support enter the new constant. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Boundary

open Filter Set MeasureTheory QFTInfra.Foundation
open scoped Topology ContDiff

variable {n N : ℕ} {K : Set (Config 2 n)} {a b : ℝ}
    {Z : Param n → ComplexConfig 2 n} {F : ComplexConfig 2 n → ℂ}

/-- Integrability only needs smoothness above the boundary on the
portion of configuration space visited by the test. -/
theorem pairing_integrable (hK : IsCompact K) (hZ : Regular K b Z)
    (hF : ∀ p ∈ interiorBox K b, ContDiffAt ℂ 1 F (Z p)) (A : Amplitude K b)
    {e s : ℝ} (he : e ∈ Ioc 0 b) (hs : s ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x => F (Z (e, s, x)) * A.val (e, s, x)) volume := by
  have hsub : Function.support (fun x => F (Z (e, s, x)) * A.val (e, s, x)) ⊆ K := by
    intro x hx
    by_contra hn
    apply hx
    change F (Z (e, s, x)) * A.val (e, s, x) = 0
    rw [A.support (e, s, x) hn, mul_zero]
  apply (integrableOn_iff_integrable_of_support_subset hsub).mp
  refine ContinuousOn.integrableOn_compact hK ?_
  intro x hx
  have hp : (e, s, x) ∈ interiorBox K b := ⟨he, hs, hx⟩
  have hp' := interior_subset K b hp
  have hi : ContinuousAt (fun y : Config 2 n => (e, s, y)) x :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
  have hz := (hZ _ hp').continuousAt.comp (f := fun y => (e, s, y)) hi
  have hf := (hF _ hp).continuousAt.comp (f := fun y => Z (e, s, y)) hz
  exact (hf.mul ((A.smooth _ hp').continuousAt.comp (f := fun y => (e, s, y)) hi)).continuousWithinAt

/-- Every fixed amplitude is uniformly bounded over heights, interpolation
parameters and configurations in the closed box. -/
theorem amplitude_bound (hK : IsCompact K) (A : Amplitude K b) :
    ∃ M : ℝ, ∀ p ∈ box K b, ‖A.val p‖ ≤ M :=
  (box_compact hK b).exists_bound_of_continuousOn fun p hp =>
    (A.smooth p hp).continuousAt.continuousWithinAt

/-- Substituting height t² doubles the common growth exponent.
The bounding constant remains free to depend on the amplitude. -/
theorem pairing_bound (hK : IsCompact K) (hZ : Regular K (a ^ 2) Z)
    (hF : ∀ p ∈ interiorBox K (a ^ 2), ContDiffAt ℂ 1 F (Z p))
    (hg : Growth Z F K (a ^ 2) N) :
    PowerBound (fun (A : Amplitude K (a ^ 2)) t s => pairing Z F A (t ^ 2) s) a (2 * N) := by
  intro A
  obtain ⟨C, hC⟩ := hg
  obtain ⟨M, hM⟩ := amplitude_bound hK A
  let B := K.indicator (fun _ => |C| * M)
  have hi : Integrable B volume :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  refine ⟨∫ x, B x, ?_⟩
  intro t ht s hs
  have he : t ^ 2 ∈ Ioc 0 (a ^ 2) :=
    ⟨sq_pos_of_pos ht.1, pow_le_pow_left₀ ht.1.le ht.2 _⟩
  have hf := pairing_integrable hK hZ hF A he hs
  change t ^ (2 * N) * ‖pairing Z F A (t ^ 2) s‖ ≤ ∫ x, B x
  rw [pairing, pow_mul]
  let g (x : Config 2 n) := F (Z (t ^ 2, s, x)) * A.val (t ^ 2, s, x)
  apply le_trans (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm (μ := volume) g)
    (pow_nonneg (sq_nonneg t) N))
  rw [← integral_const_mul]
  apply integral_mono (hf.norm.const_mul _) hi
  intro x
  change (t ^ 2) ^ N * ‖F (Z (t ^ 2, s, x)) * A.val (t ^ 2, s, x)‖ ≤ B x
  by_cases hx : x ∈ K
  · have hp : (t ^ 2, s, x) ∈ interiorBox K (a ^ 2) := ⟨he, hs, hx⟩
    rw [show B x = |C| * M from Set.indicator_of_mem hx _, norm_mul, ← mul_assoc]
    exact mul_le_mul ((hC _ hp).trans (le_abs_self _)) (hM _ (interior_subset _ _ hp))
      (norm_nonneg _) (abs_nonneg _)
  · rw [show B x = 0 from Set.indicator_of_notMem hx _, A.support (t ^ 2, s, x) hx,
      mul_zero, norm_zero, mul_zero]

#check @pairing_integrable
#print axioms pairing_integrable
#check @amplitude_bound
#print axioms amplitude_bound
#check @pairing_bound
#print axioms pairing_bound

end StressTensor.IsingIII.DoubleCone.Boundary
end
