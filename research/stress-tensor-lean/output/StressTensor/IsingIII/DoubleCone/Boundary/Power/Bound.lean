module

public import Mathlib.Analysis.Calculus.MeanValue

/-! Successive removal of boundary powers by the radial derivative
identity. No completeness assumption on the target space is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Boundary

open Set Filter
open scoped Topology

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Polynomial growth near the boundary with a common exponent.
The constant may depend on the member of the family. -/
def PowerBound (F : ι → ℝ → ℝ → E) (a : ℝ) (N : ℕ) : Prop :=
  ∀ i, ∃ C : ℝ, ∀ t ∈ Ioc 0 a, ∀ s ∈ Icc (0 : ℝ) 1, t ^ N * ‖F i t s‖ ≤ C

/-- Differentiation in the radial parameter, after removing the
factor 2t, produces another member of the same family. -/
def RadialDerivative (F : ι → ℝ → ℝ → E) (a : ℝ) : Prop :=
  ∀ i, ∃ j, ∀ t ∈ Ioc 0 a, ∀ s ∈ Icc (0 : ℝ) 1,
    HasDerivAt (fun r => F i r s) ((2 * t) • F j t s) t

variable {F : ι → ℝ → ℝ → E} {a : ℝ} {N : ℕ}

/-- On [t,a] the derivative of the weighted orbit with fixed weight
t^N is bounded uniformly, since t^N ≤ u^N for t ≤ u. -/
theorem power_step (ha : 0 < a) (hb : PowerBound F a (N + 1))
    (hd : RadialDerivative F a) : PowerBound F a N := by
  intro i
  obtain ⟨j, hder⟩ := hd i
  obtain ⟨C, hC⟩ := hb i
  obtain ⟨D, hD⟩ := hb j
  refine ⟨2 * D * a + C / a, ?_⟩
  intro t ht s hs
  have hp := pow_pos ht.1 N
  have hD₀ : 0 ≤ D := (mul_nonneg (pow_nonneg ha.le _) (norm_nonneg _)).trans
    (hD a ⟨ha, le_rfl⟩ s hs)
  have hu (u : ℝ) (hu : u ∈ Icc t a) : u ∈ Ioc 0 a := ⟨ht.1.trans_le hu.1, hu.2⟩
  have hbound (u : ℝ) (hu' : u ∈ Icc t a) :
      ‖(2 * u) • F j u s‖ ≤ 2 * D / t ^ N := by
    have hpos : 0 < u := (hu u hu').1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos zero_lt_two hpos),
      le_div_iff₀ hp]
    calc
      _ ≤ 2 * u * ‖F j u s‖ * u ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le hu'.1 N)
          (mul_nonneg (mul_nonneg zero_le_two hpos.le) (norm_nonneg _))
      _ = 2 * (u ^ (N + 1) * ‖F j u s‖) := by rw [pow_succ]; ring
      _ ≤ 2 * D := mul_le_mul_of_nonneg_left (hD u (hu u hu') s hs) zero_le_two
  have hm := (convex_Icc t a).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => F i u s) (f' := fun u => (2 * u) • F j u s)
    (fun u hu' => (hder u (hu u hu') s hs).hasDerivWithinAt) hbound
    (show a ∈ Icc t a from ⟨ht.2, le_rfl⟩) (show t ∈ Icc t a from ⟨le_rfl, ht.2⟩)
  rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hm
  calc
    _ ≤ t ^ N * (‖F i t s - F i a s‖ + ‖F i a s‖) :=
      mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ _) hp.le
    _ ≤ t ^ N * (2 * D / t ^ N * (a - t)) + a ^ N * ‖F i a s‖ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_left hm hp.le)
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1.le ht.2 N) (norm_nonneg _))
    _ ≤ 2 * D * a + C / a := by
      rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']
      refine add_le_add (mul_le_mul_of_nonneg_left (sub_le_self a ht.1.le)
        (mul_nonneg zero_le_two hD₀)) ((le_div_iff₀ ha).mpr ?_)
      rw [mul_right_comm, ← pow_succ]
      exact hC a ⟨ha, le_rfl⟩ s hs

/-- The common radial derivative identity removes the entire growth exponent. -/
theorem uniform_bound (ha : 0 < a) (hb : PowerBound F a N) (hd : RadialDerivative F a) :
    ∀ i, ∃ C : ℝ, ∀ t ∈ Ioc 0 a, ∀ s ∈ Icc (0 : ℝ) 1, ‖F i t s‖ ≤ C := by
  induction N with
  | zero => simpa only [PowerBound, pow_zero, one_mul] using hb
  | succ N ih => exact ih (power_step ha hb hd)

end StressTensor.IsingIII.DoubleCone.Boundary
end
