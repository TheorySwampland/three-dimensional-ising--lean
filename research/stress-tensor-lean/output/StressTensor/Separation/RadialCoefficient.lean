module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp

/-! Coefficient extraction for finite real powers with a Peano remainder.
Taking one coefficient descends to the quotient by little-o terms, so
every subsequent calculation uses only finite linear combinations. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Filter
open scoped Topology

def power (s : ℝ) (r : ℝ) : ℂ := (r ^ s : ℝ)

theorem power_limit {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (power s) (𝓝[>] 0) (𝓝 (power s 0)) :=
  (Complex.continuous_ofReal.comp (Real.continuous_rpow_const hs)).continuousWithinAt

theorem power_decay {s : ℝ} (hs : 0 < s) :
    Tendsto (power s) (𝓝[>] 0) (𝓝 0) := by
  simpa only [power, Real.zero_rpow hs.ne', Complex.ofReal_zero] using power_limit hs.le

theorem power_div {r : ℝ} (hr : 0 < r) (s t : ℝ) :
    power s r / power t r = power (s-t) r := by
  simp only [power, Real.rpow_sub hr, Complex.ofReal_div]

theorem power_mul {r : ℝ} (hr : 0 < r) (s t : ℝ) :
    power s r * power t r = power (s+t) r := by
  simp only [power, Real.rpow_add hr, Complex.ofReal_mul]

def negligible (n : ℝ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | Tendsto (fun r => f r / power n r) (𝓝[>] 0) (𝓝 0)}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_ofPred_eq, Pi.add_apply, add_div] at *
    simpa only [add_zero] using hf.add hg
  smul_mem' := by
    intro c f hf
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_div_assoc] at *
    simpa only [mul_zero] using hf.const_mul c

theorem negligible_iff {n : ℝ} {f : ℝ → ℂ} :
    f ∈ negligible n ↔ Tendsto (fun r => f r / power n r) (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

theorem negligible_mono {a b : ℝ} (h : a ≤ b) : negligible b ≤ negligible a := by
  intro f hf
  have H := (negligible_iff.mp hf).mul (power_limit (sub_nonneg.mpr h))
  rw [zero_mul] at H
  refine negligible_iff.mpr (H.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  have hb : power b r ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr _).ne'
  rw [← power_div hr, div_mul_eq_mul_div, ← mul_div_assoc, div_right_comm,
    mul_div_cancel_right₀ _ hb]

theorem negligible_power {a b : ℝ} (h : a < b) : power b ∈ negligible a := by
  refine negligible_iff.mpr ((power_decay (sub_pos.mpr h)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (power_div hr _ _).symm

def powerClass (n : ℝ) (q : Set.Iic n) : (ℝ → ℂ) ⧸ negligible n :=
  (negligible n).mkQ (power q.val)

private theorem strictly_larger {s t : ℝ} (h : s < t) (b : ℂ) :
    Tendsto (fun r => b * power t r / power s r) (𝓝[>] 0) (𝓝 0) := by
  simpa only [mul_zero, mul_div_assoc] using (negligible_iff.mp (negligible_power h)).const_mul b

private theorem powerClass_independent (n : ℝ) : LinearIndependent ℂ (powerClass n) := by
  classical
  refine linearIndependent_iff'.mpr ?_
  intro s c he
  simp only [powerClass, ← map_smul, ← map_sum] at he
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at he
  by_contra! h
  obtain ⟨j, hj, hc⟩ := h
  let t := s.filter fun i => c i ≠ 0
  have ht : t.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, hc⟩⟩
  let k := t.min' ht
  obtain ⟨hk, hn⟩ := Finset.mem_filter.mp (t.min'_mem ht)
  change k ∈ s at hk
  change c k ≠ 0 at hn
  have hl := negligible_iff.mp (negligible_mono k.property he)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hl
  have hsum (r : ℝ) : (∑ x ∈ s, c x * power x.val r) / power k.val r = ∑ x ∈ s, c x * power x.val r / power k.val r := by simp only [div_eq_mul_inv, Finset.sum_mul]
  simp_rw [hsum] at hl
  have hi (i : Set.Iic n) (hmem : i ∈ s) :
      Tendsto (fun r => c i * power i.val r / power k.val r) (𝓝[>] 0)
        (𝓝 (if i = k then c k else 0)) := by
    by_cases heq : i = k
    · subst i
      simp only [ite_true]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr
        (Real.rpow_pos_of_pos hr k.val).ne')).symm
    rw [ite_eq_right heq]
    by_cases h0 : c i = 0
    · simp [h0]
    have hki : k ≤ i := t.min'_le i (Finset.mem_filter.mpr ⟨hmem, h0⟩)
    exact strictly_larger (show k.val < i.val from hki.lt_of_ne (Ne.symm heq)) _
  have hh := tendsto_nhds_unique (tendsto_finsetSum s hi) hl
  exact hn (by simpa only [Finset.sum_ite_eq', hk, ite_true] using hh)

/-- The coefficient of r^n on finite expansions modulo o(r^n). -/
def radialCoefficient (n : ℝ) : (ℝ → ℂ) →ₗ[ℂ] ℂ :=
  (Finsupp.lapply (⟨n, le_rfl⟩ : Set.Iic n)).comp
    ((Finsupp.linearCombination ℂ (powerClass n)).leftInverse.comp (negligible n).mkQ)

theorem radial_zero {n : ℝ} {f : ℝ → ℂ} (hf : f ∈ negligible n) : radialCoefficient n f = 0 := by
  have he : (negligible n).mkQ f = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hf
  simp only [radialCoefficient, LinearMap.comp_apply, he, map_zero]

theorem radial_congr {n : ℝ} {f g : ℝ → ℂ} (h : f =ᶠ[𝓝[>] 0] g) :
    radialCoefficient n f = radialCoefficient n g := by
  rw [← sub_eq_zero, ← map_sub]
  apply radial_zero
  refine negligible_iff.mpr (tendsto_const_nhds.congr' ?_)
  filter_upwards [h] with t ht
  simp only [Pi.sub_apply, ht, sub_self, zero_div]

theorem radial_power (n b : ℝ) :
    radialCoefficient n (power b) = if b = n then 1 else 0 := by
  by_cases h : b ≤ n
  · let t : Set.Iic n := ⟨b,h⟩
    have he := LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr (powerClass_independent n)) (Finsupp.single t 1)
    rw [Finsupp.linearCombination_single, one_smul] at he
    change ((Finsupp.linearCombination ℂ (powerClass n)).leftInverse
      (powerClass n t)) ⟨n, le_rfl⟩ = _
    simp only [he, Finsupp.single_apply, t, Subtype.mk.injEq]
  have hb := lt_of_not_ge h
  rw [ite_eq_right hb.ne', radial_zero (negligible_power hb)]

end StressTensor.Separation
end
