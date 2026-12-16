module

public import UniqueCFT.Lattice.Fusion.Leg.Dose
public import IsingI.BoxHit.Definition
import UniqueCFT.Lattice.Sharp.WindowScale
import NonzeroQFT.AtlasUpperCubeGeometry
import NonGaussianQFT.Fourier.Energy
import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Scale.Ratio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Total external field mass in units of the susceptibility density.
The finite set of retained sites is completely arbitrary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open QFTModel.Ising3D Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius mem_box_iff_latticeRadius_le boxSusceptibility box_card_cast axialCorrelation)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState (selectionMMS hasEnergyBound)
open IsingI.BoxHit (density density_pos)
open scoped Topology

variable (ν : CriticalState) (p : NormalizationTest) {f : RealTest} {l r : ℝ}

theorem density_normalization :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      0 < normalization ν p (n : ℝ)⁻¹ ∧
      Real.sqrt (density ν n) ≤ C * normalization ν p (n : ℝ)⁻¹ := by
  obtain ⟨A,hA,h₁⟩ := (hasEnergyBound ν).exists_susceptibility_le_axial (selectionMMS ν)
  obtain ⟨B,hB,h₂⟩ := Sharp.exists_axial_normalization ν p
  have he : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact inv_pos.mpr (Nat.cast_pos.mpr hn)
  refine ⟨Real.sqrt (A*B),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ),he.eventually h₂] with n hn ha
  rw [one_div,inv_inv,Nat.floor_natCast] at ha
  have hz : 0 ≤ normalization ν p (n : ℝ)⁻¹ := Real.sqrt_nonneg _
  have hd : Real.sqrt (density ν n) ≤ Real.sqrt (A*B) * normalization ν p (n : ℝ)⁻¹ := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity),mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ha hA.le)
    change boxSusceptibility ν n / (n:ℝ)^3 ≤ _
    rw [div_le_iff₀ (by positivity)]
    exact (h₁ n hn).trans_eq (by ring)
  exact ⟨pos_of_mul_pos_right ((Real.sqrt_pos.mpr (density_pos ν hn)).trans_le hd)
    (Real.sqrt_nonneg _),hd⟩

omit ν p in
private theorem sample_mass (hf : Mixing.WindowTest l r f) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 0 < n → ∀ S : Finset Site,
      ((n:ℝ)⁻¹)^3 * (∑ i ∈ S, f (latticePoint (n:ℝ)⁻¹ i)) ≤ B := by
  have hc : IsCompact (tsupport ⇑f) := hf.1
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn f.continuous.continuousOn
  let R := ⌈r⌉₊
  let C := max A 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨(2*(R:ℝ)+1)^3 * C,by positivity,?_⟩
  intro n hn S
  let g (i : Site) := f (latticePoint (n:ℝ)⁻¹ i)
  let U := S.filter (fun i => g i ≠ 0)
  have hs : U ⊆ box (R*n) := by
    intro i hi
    have h := (test_on hf hn (Finset.mem_filter.mp hi).2).2
    have ht := h.trans_le (mul_le_mul_of_nonneg_right (Nat.le_ceil r) (Nat.cast_nonneg n))
    exact mem_box_iff_latticeRadius_le.mpr (by exact_mod_cast ht.le)
  have hg : (∑ i ∈ S, g i) ≤ (U.card:ℝ) * C := by
    have he : ∑ i ∈ U, g i = ∑ i ∈ S, g i := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hi'
      by_contra h
      exact hi' (Finset.mem_filter.mpr ⟨hi,h⟩)
    rw [← he,← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i hi
    have hx := hA _ (subset_tsupport _ (Finset.mem_filter.mp hi).2)
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hx.trans (le_max_left _ _)))
  have hcard : (U.card:ℝ) ≤ ((2*(R:ℝ)+1) * n)^3 := by
    refine (Nat.cast_le.mpr (Finset.card_le_card hs)).trans ?_
    change ((ConstructiveQFT.Model.Ising3D.ScalingLimit.box (R*n)).card:ℝ) ≤ _
    rw [box_card_cast,Nat.cast_mul]
    apply pow_le_pow_left₀ (by positivity)
    have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [h₁]
  refine (mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_right hcard hC.le))
    (by positivity : 0 ≤ ((n:ℝ)⁻¹)^3)).trans_eq ?_
  have hnp : 0 < (n:ℝ) := by positivity
  field_simp

/-- The estimate uses the physical support of f, independently of
the shape or size of the ambient finite volume. -/
theorem window_dose (hf : Mixing.WindowTest l r f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ S : Finset Site,
      (∑ i ∈ S, dose ν p n f i) ≤ C / Real.sqrt (density ν n) := by
  obtain ⟨A,hA,ha⟩ := density_normalization ν p
  obtain ⟨B,hB,hb⟩ := sample_mass hf
  refine ⟨B*A,mul_pos hB hA,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),ha] with n hn hp
  intro S
  unfold dose
  rw [← Finset.mul_sum,div_mul_eq_mul_div]
  apply (div_le_div_of_nonneg_right (hb n hn S) hp.1.le).trans
  rw [div_le_div_iff₀ hp.1 (Real.sqrt_pos.mpr (density_pos ν hn)),mul_assoc]
  exact mul_le_mul_of_nonneg_left hp.2 hB.le

end UniqueCFT.Fusion
end
