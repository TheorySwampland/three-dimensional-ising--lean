module

public import StressTensor.Unit.Strong
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A separated self-pair determines the modulus of each varying shear
unit under every real dilation. No sign of either unit is presupposed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit.Channel

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable (j : Channel) {ν : CriticalState} {z : ℝ → NormalizationFactor}
    {L : ℝ → ℝ × ℝ} {K : MixedKernel} {y : Point 2} {a b : ℝ}

def pair (K : MixedKernel) (y : Point 2) : ℝ :=
  K 2 0 ![0, y] Fin.elim0 ![j.polarization, j.polarization]

def PairLaw (K : MixedKernel) : Prop :=
  ∃ y : Point 2, y ≠ 0 ∧ j.pair K y ≠ 0 ∧
    ∀ b : ℝ, 0 < b → b ^ 6 * j.pair K (b • y) = j.pair K y

def pairAt (ν : CriticalState) (z : ℝ → NormalizationFactor) (L : ℝ → ℝ × ℝ)
    (y : Point 2) (a : ℝ) : ℝ :=
  latticeMoment ν z (L a⁻¹) a ![0, roundSite a y] Fin.elim0
    ![j.polarization, j.polarization]

theorem pair_limit (hm : MovingScaleLimit ν z L K) (hy : y ≠ 0) :
    Tendsto (j.pairAt ν z L y) (𝓝[>] 0) (𝓝 (j.pair K y)) := by
  refine hm 2 0 ![0, y] Fin.elim0 (separated_pair hy) _
    (fun a => ![0, roundSite a y]) (fun _ => Fin.elim0) ?_ (fun i => Fin.elim0 i)
  intro i
  fin_cases i
  · have h0 (a : ℝ) : latticePoint a 0 = 0 := by ext d; simp [latticePoint]
    simp only [Fin.zero_eta, Matrix.cons_val_zero, h0]
    exact tendsto_const_nhds
  exact sample_tendsto (x := ![y]) (p := sample ![y]) (fun _ ha => nearest _ ha) 0

theorem unit_ne (hm : MovingScaleLimit ν z L K) (hy : y ≠ 0) (hk : j.pair K y ≠ 0) :
    ∀ᶠ R : ℝ in atTop, j.amount (L R) ≠ 0 := by
  filter_upwards [((j.pair_limit hm hy).comp tendsto_inv_atTop_nhdsGT_zero).eventually_ne hk]
    with R he
  intro h
  apply he
  simp only [Function.comp_apply, pairAt, latticeMoment, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, contraction, inv_inv, h, div_zero, zero_div,
    zero_mul, integral_zero]

theorem pair_dilate (ν : CriticalState) (z : ℝ → NormalizationFactor) (L : ℝ → ℝ × ℝ)
    (hb : 0 < b) (hu : j.amount (L a⁻¹) ≠ 0) :
    b ^ 6 * j.pairAt ν z L (b • y) (b * a) =
      (j.amount (L a⁻¹) / j.amount (L (b * a)⁻¹)) ^ 2 * j.pairAt ν z L y a := by
  have hs : roundSite (b*a) (b • y) = roundSite a y := by
    funext i
    simp only [roundSite, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hb.ne']
  simp only [pairAt, hs, latticeMoment, Fin.prod_univ_two, Fin.prod_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, contraction, mul_one]
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  have e (x y r s : ℝ) (hr : r ≠ 0) :
      b ^ 6 * (x / s / (b*a)^3 * (y / s / (b*a)^3)) =
        (r / s)^2 * (x / r / a^3 * (y / r / a^3)) := by
    by_cases hv : s = 0
    · simp [hv]
    by_cases ha : a = 0
    · simp [ha]
    field_simp
  exact e _ _ _ _ hu

private theorem pair_mesh (hb : 0 < b) :
    Tendsto (fun a : ℝ => b*a) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using ((show Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0)
      from nhdsWithin_le_nhds).const_mul b)
  filter_upwards [self_mem_nhdsWithin] with a ha using mul_pos hb ha

/-- The two occurrences of the unknown unit in the microscopic
self-pair recover its absolute value, without choosing its sign. -/
theorem slow_of_pair (hm : MovingScaleLimit ν z L K) (hy : y ≠ 0)
    (hk : j.pair K y ≠ 0) (hb : 0 < b) (hd : b ^ 6 * j.pair K (b • y) = j.pair K y) :
    Tendsto (fun R : ℝ => |j.amount (L (b * R))| / |j.amount (L R)|) atTop (𝓝 1) := by
  have hp := j.pair_limit hm hy
  have hq := ((j.pair_limit hm (smul_ne_zero hb.ne' hy)).comp (pair_mesh hb)).const_mul (b ^ 6)
  rw [hd] at hq
  have ht := hq.div hp hk
  rw [div_self hk] at ht
  have he : Tendsto (fun a : ℝ =>
      (j.amount (L a⁻¹) / j.amount (L (b*a)⁻¹)) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    refine ht.congr' ?_
    filter_upwards [hp.eventually_ne hk,
      tendsto_inv_nhdsGT_zero.eventually (j.unit_ne hm hy hk)] with a hne hu
    rw [Pi.div_apply, Function.comp_apply, j.pair_dilate ν z L hb hu,
      mul_div_cancel_right₀ _ hne]
  have hs := he.sqrt
  rw [Real.sqrt_one] at hs
  have hg : Tendsto (fun R : ℝ => (b * R)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_id.const_mul_atTop hb)
  refine (hs.comp hg).congr fun R => ?_
  simp only [Function.comp_apply, Real.sqrt_sq_eq_abs, abs_div, inv_inv,
    mul_inv, inv_mul_cancel_left₀ hb.ne']

end StressTensor.Unit.Channel
end
