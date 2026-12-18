module

public import StressTensor.Ward.Remainder.Power
public import StressTensor.Ward.Cover
import StressTensor.Agreement.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform summation over every actual grid center, including the
occupied boundary labels with centers outside the observation box. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward.Remainder

open Filter QFTInfra.Foundation QFTModel.Ising3D
open Contact (physicalBox coarseSide coarseSide_pos coarse_size_large)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {m s : ℕ} {f : Fin m → RealTest}
    {a h R C A η L : ℝ} {V : ℝ → Site → Variation}

theorem grid_bound (hR : 1 ≤ R) (ha : 0 < a) (ha' : a ≤ 1) (hh : 0 < h)
    (hs : 0 < s) (hs' : a*s ≤ 1) (hw : h/2 ≤ a*s) (hL : 0 ≤ L)
    (hb : ∀ o ∈ physicalBox (2*R) a,
      |anchored ν (Finset.Subset.refl (physicalBox R a)) s o (V a o) (weights z a f)| ≤
        h^3 * L) :
    |averaged ν (physicalBox R a) s z a f (V a)| ≤ (2*(2*R)+1)^3 * (8*L) := by
  have hc := Agreement.physical_box_volume ha ha' (by linarith : 0 ≤ 2*R)
  have ht : 0 < (s:ℝ) := by positivity
  have hp : 0 ≤ (s:ℝ)^(-3:ℝ) := by positivity
  rw [averaged_all hR ha hs hs',centeredSum,abs_mul,abs_of_nonneg hp]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hp).trans ?_
  calc
    _ ≤ (s:ℝ)^(-3:ℝ) * ∑ _ ∈ physicalBox (2*R) a, (2*(a*s))^3 * L := by
      apply mul_le_mul_of_nonneg_left _ hp
      exact Finset.sum_le_sum fun o ho => (hb o ho).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hh.le (by linarith) 3) hL)
    _ = ((physicalBox (2*R) a).card:ℝ)*a^3 * (8*L) := by
      rw [Finset.sum_const,nsmul_eq_mul,Real.rpow_neg ht.le,Real.rpow_ofNat]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

theorem vanishes_of_centers (hR : 1 ≤ R) (hC : 0 ≤ C) (hA : 0 ≤ A) (hη : 0 < η)
    (hb : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ o ∈ physicalBox (2*R) a,
      |anchored ν (Finset.Subset.refl (physicalBox R a)) (coarseSide h a⁻¹) o
        (V a o) (weights z a f)| ≤ h^3 * (C*h + A*h^η)) :
    Vanishes (grid ν z f R V) := by
  have ht : Tendsto (fun h => h) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hp := (((ht.const_mul C).add ((Unit.Ratio.small_power hη).const_mul A)).const_mul 8).const_mul
    ((2*(2*R)+1)^3)
  simp only [mul_zero,add_zero] at hp
  rw [vanishes_iff]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,hb,hp.eventually_le_const hε,
    ht.eventually_le_const (show (0:ℝ)<1/2 by norm_num)] with h hh hc he hh'
  change 0 < h at hh
  filter_upwards [self_mem_nhdsWithin,hc,ht.eventually_le_const zero_lt_one,
    tendsto_inv_nhdsGT_zero.eventually (coarse_size_large hh)] with a ha hba ha' hsize
  change 0 < a at ha
  obtain ⟨hl,hu⟩ := width_bounds ha hsize
  exact (grid_bound (V := V) (z := z) (f := f) (L := C*h+A*h^η)
    hR ha ha' hh (coarseSide_pos _ _) (by linarith) hl (by positivity) hba).trans he

end StressTensor.Ward.Remainder
end
