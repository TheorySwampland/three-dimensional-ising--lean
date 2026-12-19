module

public import StressTensor.IsingIII.Fluctuation.Active
public import StressTensor.IsingIII.Fluctuation.Stencil
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The number of active pairs is at least a positive constant times
the reciprocal cell volume. The concentration scale is the square root
of the cell volume, independently of the dynamics of continuum fields. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Fluctuation

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
open scoped Topology
open StressTensor.IsingIII.Covariance

private theorem scale_interval {a d D m L P : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hD : 0 < D) (hm : D / a ^ 3 ≤ m) (hL : 0 ≤ L)
    (hp : m * d ^ 2 * P ^ 2 ≤ blockConstant ^ 2 * (2 + L) ^ 2) :
    P ≤ 2 * blockConstant / (Real.sqrt D * d) * (1 + L) * a ^ (3 / 2 : ℝ) := by
  have hb := blockConstant_pos
  have he : (a ^ (3 / 2 : ℝ)) ^ 2 = a ^ 3 := by
    rw [← Real.rpow_mul_natCast ha.le]
    norm_num
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < D / a ^ 3 * d ^ 2 by positivity)
  calc
    _ ≤ m * d ^ 2 * P ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (sq_nonneg _)) (sq_nonneg _)
    _ ≤ blockConstant ^ 2 * (2 + L) ^ 2 := hp
    _ ≤ blockConstant ^ 2 * (2 * (1 + L)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (sq_nonneg _)
    _ = _ := by
      simp only [mul_pow, div_pow, he, Real.sq_sqrt hD.le]
      field_simp

/-- The microscopic statement needs only the free critical state and
the two positive lattice calibrations. The same constant works for all
translations of all intervals at a given sufficiently small mesh. -/
theorem lattice_fluctuation (ν : CriticalState) (ℓ : ℝ × ℝ)
    (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (H : Point 2 → Tensor)
    (hH : IsTensorTest H) (hs : HasShear H) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ),
      c / a ^ 3 ≤ (∫ σ, (stressSum ℓ H a σ) ^ 2 ∂ν.val.toMeasure) ∧
      ∀ b L : ℝ, 0 ≤ L →
        ν.val.toMeasure.real {σ | |stressSum ℓ H a σ - b| ≤ L} ≤
          M * (1 + L) * a ^ (3 / 2 : ℝ) := by
  obtain ⟨d, D, hd, hd', hDens, hp⟩ := active_pairs hD hF hH hs
  have hb := blockConstant_pos
  refine ⟨D * d ^ 2 / blockConstant ^ 2, 2 * blockConstant / (Real.sqrt D * d),
    by positivity, by positivity, ?_⟩
  filter_upwards [hp, self_mem_nhdsWithin] with a hpa ha
  change 0 < a at ha
  obtain ⟨s, hn, hsep, hactive⟩ := hpa
  have hn' : 0 < s.card := Nat.cast_pos.mp ((div_pos hDens (pow_pos ha 3)).trans_le hn)
  have hloc : LocalIncrement (stressSum ℓ H a) :=
    fun _ _ _ _ => stress_difference ℓ ha hH
  obtain ⟨hm, hi⟩ := pair_bounds ν (continuous_stressSum ℓ ha hH) hloc hn' hsep hd.le hd' hactive
  refine ⟨?_, fun b L hL => scale_interval ha hd hDens hn hL (hi b L hL)⟩
  calc
    _ = D / a ^ 3 * d ^ 2 / blockConstant ^ 2 := by ring
    _ ≤ _ := (div_le_iff₀ (pow_pos hb _)).mpr
      ((mul_le_mul_of_nonneg_right hn (sq_nonneg _)).trans (hm.trans_eq (mul_comm _ _)))

end StressTensor.IsingIII.Fluctuation
end
