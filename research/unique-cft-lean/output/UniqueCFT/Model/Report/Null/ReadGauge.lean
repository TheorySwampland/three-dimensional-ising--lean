module

public import UniqueCFT.Model.Report.Null.BaseMode
public import UniqueCFT.Lattice.Report.Null.Gauge
import Mathlib.Analysis.PSeries
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One gauge of order two above the radial energy controls the
entire sum over localized layers. The same bound holds uniformly
over all readings in the domain of this gauge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Radial (level coordinate coordinate_le packetRadius
  packetRadius_one packetRadius_pos reading_sum)
open _root_.UniqueCFT.Report.Radial (cut)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Classical

variable {A : Type} (a : A) (f : ↥(localized A))

theorem slice_gauge (p j : ℕ) (x : Site → A) :
    |slice a j f x| ≤ (2^p * gauge p f) / ((j:ℝ)+1)^p := by
  have hp : 0 ≤ gauge p f := apply_nonneg _ _
  cases j with
  | zero =>
    rw [slice_zero,Nat.cast_zero,zero_add,one_pow,div_one]
    exact (gauge_point p f _).trans (le_mul_of_one_le_left hp (one_le_pow₀ (by norm_num)))
  | succ j =>
    rw [slice_succ,le_div_iff₀' (by positivity)]
    have he : ∀ i ∈ box j, cut a (j+1) x i = cut a j x i := by
      intro i hi
      have h₁ := mem_box_iff_latticeRadius_le.mpr
        ((mem_box_iff_latticeRadius_le.mp hi).trans (Nat.le_succ _))
      rw [cut_box a _ _ h₁,cut_box a _ _ hi]
    have hg := gauge_gap p f he
    have hj : ((j+1:ℕ):ℝ)+1 ≤ 2*(1+(j:ℝ)) := by
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) j]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hj p)
      (abs_nonneg _)).trans ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left hg (by positivity)

variable [Fintype A] {μ : FieldLaw} {K : Kernel A} {R Δ d : ℝ}
    (hL : Local K R) (hr : R < 1/2)

theorem layer_gauge (hs : IsScaleCovariant μ Δ) {p : ℕ} (hd : d ≤ (p:ℝ)) (j : ℕ) :
    ‖coordinate hs d (packetRadius j) ((layers μ hL hr a f).val j)‖ ≤
      ((10:ℝ)^p * 2^(p+2) * (1 / ((j:ℝ)+1)^2)) * gauge (p+2) f := by
  refine (coordinate_le hs d (packetRadius_pos j) _).trans ?_
  have hr' := Real.rpow_le_rpow_of_exponent_le (packetRadius_one j) hd
  rw [Real.rpow_natCast] at hr'
  have hu := readField_norm μ hL a (box j) (slice_gauge a f (p+2) j)
  rw [layers_apply]
  refine (mul_le_mul hr' hu (norm_nonneg _) (pow_nonneg (packetRadius_pos _).le _)).trans_eq ?_
  rw [packetRadius,mul_pow]
  field_simp
  ring

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)

theorem radialRead_gauge (hL : Local K R) (hr : R < 1/2) (a : A) (d : ℝ) :
    ∃ k : ℕ, ∃ C : ℝ, ∀ f : ↥(localized A),
      ‖radialRead hμ hcf hL hr a d f‖ ≤ C * gauge k f := by
  rcases lt_or_ge d 0 with hd|hd
  · refine ⟨0,0,fun f => ?_⟩
    have hz : radialRead hμ hcf hL hr a d f = 0 :=
      Subtype.ext (_root_.UniqueCFT.Radial.negative_level hμ hcf hd
        (radialRead hμ hcf hL hr a d f).property)
    rw [hz,zero_mul]
    change ‖(0 : _root_.UniqueCFT.Radial.Space μ)‖ ≤ 0
    exact norm_zero.le
  obtain ⟨k,hk⟩ := exists_nat_gt d
  have hs : Summable (fun i : ℕ => 1 / ((i:ℝ)+1)^2) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))
  have hsum := (hs.mul_left ((10:ℝ)^k * 2^(k+2))).hasSum
  refine ⟨k+2,∑' i : ℕ, (10:ℝ)^k * 2^(k+2) * (1 / ((i:ℝ)+1)^2),fun f => ?_⟩
  exact (reading_sum hμ hcf hd (layers μ hL hr a f)).norm_le_of_bounded
    (hsum.mul_right (gauge (k+2) f)) (layer_gauge a f hL hr hcf.1 hk.le)

end UniqueCFT.Report.Null
end
