module

public import UniqueCFT.Lattice.Even.Grid
public import UniqueCFT.Lattice.TwoPoint.Profile
import UniqueCFT.Lattice.BubblePower
import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Fourier.Energy
import NonGaussianQFT.Scale.Ratio
import NonGaussianQFT.Fourier.Damping

/-! Domination of the normalized covariance for any pair of samplers.
The strict sliding exponent below 3/2 keeps the square of the dominating
kernel locally integrable, including where the nearest sites coincide. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sampling

open Filter QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (spinCorrelation axialCorrelation)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState
  (hasEnergyBound selectionMMS spinCorrelation_le_axial axial_antitone spinCorrelation_nonneg)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice.Fourier (abs_spinCorrelation_le_one)
open scoped Topology

/-- The cross covariance between the two sampled spin fields. -/
def pair (ν : CriticalState) (p : NormalizationTest) {a : ℝ} (P Q : Grid a)
    (x y : Point 2) : ℝ :=
  spinCorrelation ν (Q.site y - P.site x) / normalization ν p a ^ 2

variable {a : ℝ} {x y : Point 2}

theorem pair_nonneg (ν : CriticalState) (p : NormalizationTest) (P Q : Grid a) :
    0 ≤ pair ν p P Q x y :=
  div_nonneg (spinCorrelation_nonneg ν _) (sq_nonneg _)

private theorem coordinate_gap (ha : 0 < a) (P Q : Grid a) (hxy : x ≠ y) :
    ∃ i, ‖y - x‖ / (4 * a) ≤ ((Q.site y - P.site x) i).natAbs ∨ ‖y - x‖ ≤ 4 * a := by
  have ht : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hxy.symm
  obtain ⟨i, hi⟩ : ∃ i, ‖y - x‖ ≤ ‖(y - x) i‖ := by
    by_contra! h
    exact lt_irrefl _ ((pi_norm_lt_iff ht).mpr h)
  refine ⟨i, or_iff_not_imp_right.mpr fun h => ?_⟩
  have hx := (norm_le_pi_norm (latticePoint a (P.site x) - x) i).trans (P.close x)
  have hy := (norm_le_pi_norm (latticePoint a (Q.site y) - y) i).trans (Q.close y)
  have he : ‖y - x‖ ≤ a * ((Q.site y - P.site x) i).natAbs + 2 * a := by
    rw [TwoPoint.mul_natAbs ha, Pi.sub_apply, Int.cast_sub]
    refine hi.trans ?_
    simp only [latticePoint, Pi.sub_apply, Real.norm_eq_abs, abs_le] at hx hy
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have h₁ := le_abs_self (a * ((Q.site y i : ℝ) - P.site x i))
    have h₂ := neg_le_abs (a * ((Q.site y i : ℝ) - P.site x i))
    apply abs_le.mpr
    constructor <;> linarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * a)]
  linarith

/-- Use the axial value at radius one in the microscopic region. -/
private theorem axial_control (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ}, 0 < a → ∀ (P Q : Grid a) (x y : Point 2), x ≠ y →
      spinCorrelation ν (Q.site y - P.site x) ≤
        C * axialCorrelation ν ⌊max 1 (‖y - x‖ / (4 * a))⌋₊ := by
  have hp := (hasEnergyBound ν).axial_pos (selectionMMS ν) 1
  let C := max 1 (axialCorrelation ν 1)⁻¹
  have hc : 1 ≤ C := le_max_left _ _
  refine ⟨C, zero_lt_one.trans_le hc, ?_⟩
  intro a ha P Q x y hxy
  by_cases hnear : ‖y - x‖ ≤ 4 * a
  · rw [max_eq_left ((div_le_one (by positivity : 0 < 4 * a)).mpr hnear), Nat.floor_one]
    refine (le_abs_self _).trans ((abs_spinCorrelation_le_one ν _).trans ?_)
    exact (inv_mul_cancel₀ hp.ne').symm.le.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le)
  obtain ⟨i, hi⟩ := coordinate_gap ha P Q hxy
  have hdist := hi.resolve_right hnear
  rw [max_eq_right ((one_le_div (by positivity : 0 < 4 * a)).mpr (le_of_not_ge hnear))]
  have hn : ⌊‖y - x‖ / (4 * a)⌋₊ ≤ ((Q.site y - P.site x) i).natAbs := by
    simpa only [Nat.floor_natCast] using Nat.floor_mono hdist
  exact (spinCorrelation_le_axial ν _ i).trans ((axial_antitone ν hn).trans
    (le_mul_of_one_le_left (spinCorrelation_nonneg ν _) hc))

private theorem combine {D t β r A G H C L b : ℝ}
    (ha : 0 < a) (hD : 0 < D) (ht : 0 < t) (hβ : 0 ≤ β)
    (hA : 0 ≤ A) (hb : 0 ≤ b) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hr : t / (4*a) ≤ r) (hg : G ≤ C * A)
    (hp : (r / (D/a)) ^ β * A ≤ L * H) {J : ℝ} (hj : H / b ≤ J) :
    G / b ≤ C * L * J * (4 * D) ^ β * t ^ (-β) := by
  have hdist : t / (4 * D) ≤ r / (D / a) := by
    rw [div_div_eq_mul_div]
    rw [div_le_div_iff₀ (by positivity : 0 < 4 * D) hD]
    have h := (div_le_iff₀ (by positivity : 0 < 4 * a)).mp hr
    linarith only [mul_le_mul_of_nonneg_right h hD.le]
  have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ t / (4 * D)) hdist hβ
  have ha' := (mul_le_mul_of_nonneg_right hpow hA).trans hp
  have hleft := mul_le_mul_of_nonneg_left hg
    (Real.rpow_nonneg (by positivity : 0 ≤ t / (4 * D)) β)
  have hs : (t / (4 * D)) ^ β * G ≤ C * L * H := by
    linarith only [hleft, mul_le_mul_of_nonneg_left ha' hC]
  have hfinal := (div_le_div_of_nonneg_right hs hb).trans
    (show C * L * H / b ≤ C * L * J by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hj (mul_nonneg hC hL))
  rw [mul_div_assoc] at hfinal
  have hq := (le_div_iff₀' (Real.rpow_pos_of_pos (by positivity : 0 < t / (4 * D)) β)).mpr hfinal
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv]
  rwa [Real.div_rpow ht.le (by positivity), div_div_eq_mul_div] at hq

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel}

/-- The constant is uniform over the grids at a given physical diameter.
It is enough that the lattice fields converge on the given subsequence. -/
theorem pair_bound (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) {D : ℝ} (hD : 0 < D) :
    ∃ β C : ℝ, 1 < β ∧ β < 3/2 ∧ 0 < C ∧ ∀ᶠ n in atTop,
      ∀ (P Q : Grid (mesh n)) (x y : Point 2), x ≠ y → ‖y - x‖ ≤ D →
        pair ν p P Q x y ≤ C * ‖y - x‖ ^ (-β) := by
  obtain ⟨β, L, hβ, hβ', hL, hpow⟩ := TwoPoint.axial_lower_power ν
  obtain ⟨C, hC, hax⟩ := axial_control ν
  let J := |radial K D| + 1
  have hJ : 0 < J := by unfold J; positivity
  have hj := (TwoPoint.tendsto_radial (ν := ν) hμ hK hD).eventually_le_const
    (show radial K D < J from (le_abs_self _).trans_lt (lt_add_one _))
  refine ⟨β, C * L * J * (4 * D) ^ β, hβ, hβ', by positivity, ?_⟩
  filter_upwards [hj, hμ.1.2.eventually_le_const hD] with n hn hsmall
  intro P Q x y hxy ht
  have ha := hμ.1.1 n
  let r := max 1 (‖y - x‖ / (4 * mesh n))
  have hr : r ≤ D / mesh n := max_le ((one_le_div ha).mpr hsmall)
    (div_le_div₀ hD.le ht ha (by linarith))
  exact combine ha hD (norm_sub_pos_iff.mpr hxy.symm) (zero_le_one.trans hβ.le)
    (spinCorrelation_nonneg ν _) (sq_nonneg _) hC.le hL.le (le_max_right _ _)
    (hax ha P Q x y hxy) (hpow r _ (le_max_left _ _) hr) hn

end UniqueCFT.Sampling
end
