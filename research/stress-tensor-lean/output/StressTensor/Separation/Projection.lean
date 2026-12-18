module

public import StressTensor.Separation.Spectrum
public import StressTensor.Separation.Taylor
public import UniqueCFT.Conformal.Radial.Spectrum
import Mathlib.Tactic.Linarith

/-! Finite radial expansions through any prescribed degree on the actual
sphere space. The outer state may vary continuously with the radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Filter UniqueCFT.Radial UniqueCFT.CompactBound
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ)

def levels (n : ℕ) : Finset ℝ := (finite_levels hμ hcf n).toFinset.erase 0

theorem levels_pos {n : ℕ} {q : ℝ} (hq : q ∈ levels hμ hcf n) : 0 < q := by
  obtain ⟨hn,hm⟩ := Finset.mem_erase.mp hq
  exact lt_of_le_of_ne ((finite_levels hμ hcf n).mem_toFinset.mp hm).1 hn.symm

theorem component_sum (n : ℕ) (x : Space μ) (r : ℝ) :
    (∑ q ∈ (finite_levels hμ hcf n).toFinset, r ^ q • component hcf.1 q x) =
    component hcf.1 0 x + ∑ q ∈ levels hμ hcf n, r ^ q • component hcf.1 q x := by
  let s := (finite_levels hμ hcf n).toFinset
  by_cases h : 0 ∈ s
  · simpa only [s,levels,Real.rpow_zero,one_smul] using
      (Finset.add_sum_erase s (fun q => r ^ q • component hcf.1 q x) h).symm
  have hz : component hcf.1 0 x = 0 := by
    by_contra hv
    exact h ((finite_levels hμ hcf n).mem_toFinset.mpr
      ⟨le_rfl, Nat.cast_nonneg _, _, hv, proj_eigen _ _ _⟩)
  rw [hz, zero_add, levels, Finset.erase_eq_of_notMem h]

include hμ in
theorem transfer_remainder (n : ℕ) (x : Space μ) :
    ∃ g : ℝ, 0 < g ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
    ‖S hcf.1 (-Real.log r) x - (component hcf.1 0 x +
      ∑ q ∈ levels hμ hcf n, r ^ q • component hcf.1 q x)‖ ≤
        r ^ ((n : ℝ) + g) * ‖x‖ := by
  obtain ⟨g,hg,hr⟩ := gap (finite_levels hμ hcf) n
  refine ⟨g,hg,?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hrp hr1
  have ht := neg_nonneg.mpr (Real.log_nonpos (show 0 < r from hrp).le
    (show r < 1 from hr1).le)
  have he := UniqueCFT.CompactBound.remainder (S_compact hμ hcf.1 one_pos)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (S_selfAdjoint hμ hcf 1))
    (fun _ _ hx h => eigen_bounds hμ hcf hx h) ht
    (fun _ _ h => mode_of_one hμ hcf h _ ht)
    (fun _ => (finite_levels hμ hcf n).mem_toFinset) hr x
  rw [← component_sum hμ hcf]
  simpa only [neg_neg, Real.rpow_def_of_pos (show 0 < r from hrp), component] using he

theorem spectral_coefficient (n : ℕ) (x : Space μ) {Y : ℝ → Space μ}
    (hY : ContinuousAt Y 0) :
    radialCoefficient n (fun r => (⟪S hcf.1 (-Real.log r) x, Y r⟫ : ℂ)) =
      radialCoefficient n (fun r => (⟪component hcf.1 0 x, Y r⟫ : ℂ)) +
        ∑ q ∈ levels hμ hcf n, radialCoefficient n
          (fun r => power q r * (⟪component hcf.1 q x, Y r⟫ : ℂ)) := by
  rw [← radial_sum _ _ (fun q r => power q r * (⟪component hcf.1 q x, Y r⟫ : ℂ)),
    ← radial_add]
  obtain ⟨g,hg,he⟩ := transfer_remainder hμ hcf n x
  apply radial_eq
  apply negligible_iff.mpr
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := ((negligible_iff.mp (negligible_power
    (show (n : ℝ) < (n : ℝ) + g by linarith))).norm.mul_const ‖x‖).mul
    (hY.norm.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  rw [norm_zero,zero_mul,zero_mul] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [he, self_mem_nhdsWithin] with r hr hrp
  have hi := (norm_inner_le_norm (𝕜 := ℝ) _ (Y r)).trans
    (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
  simp only [inner_sub_left, inner_add_left, sum_inner, sphere_smul_left, Real.norm_eq_abs] at hi
  simp only [power, norm_div, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (show 0 < r from hrp) _)]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hi (Real.rpow_pos_of_pos hrp _).le

end StressTensor.Separation
end
