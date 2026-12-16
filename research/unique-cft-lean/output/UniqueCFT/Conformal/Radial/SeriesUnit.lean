module

public import UniqueCFT.Conformal.Radial.BoundedSeries
public import UniqueCFT.Conformal.Radial.Essential
import Mathlib.Tactic.Positivity

/-! Exact unit-radius representatives of every radial mode. Their
single nonzero layer is bounded by smoothing, and reading them gives
the identity at their own label and zero at every other label. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open MeasureTheory Filter
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d e : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)

include hμ in
theorem unit_bounded {w : Space μ} (hw : Mode hcf.1 d w) :
    (Pi.single (0 : ℕ) w.val : ℕ → Ambient μ) ∈ boundedSeries μ := by
  obtain ⟨C,_,hc⟩ := mode_bound hμ hcf.1 d
  refine ⟨fun i => ?_,Pi.single (0:ℕ) (C*‖w‖),fun i => ?_,fun _ => ?_⟩
  · by_cases hi : i = 0
    · subst i
      rw [Pi.single_eq_same]
      exact localSpace_mono μ (show inside 1 ⊆ inside (packetRadius 0) from
        fun _ h => lt_of_lt_of_le h (packetRadius_one _)) (below_inside μ w.property)
    · rw [Pi.single_eq_of_ne hi]
      exact Submodule.zero_mem _
  · by_cases hi : i = 0
    · subst i
      rw [Pi.single_eq_same,Pi.single_eq_same]
      exact hc _ hw
    · rw [Pi.single_eq_of_ne hi,Pi.single_eq_of_ne hi]
      filter_upwards [Lp.coeFn_zero ℝ 2 μ.toMeasure] with ω he
      rw [he,Pi.zero_apply,abs_zero]
  · exact summable_of_ne_finset_zero (s := {0}) fun i hi => by
      rw [Pi.single_eq_of_ne (show i ≠ 0 by simpa using hi),mul_zero]

def representative (d : ℝ) : level hcf.1 d →ₗ[ℝ] boundedSeries μ where
  toFun w := ⟨Pi.single 0 w.val.val,unit_bounded hμ hcf ((mem_level_iff hμ hcf).mp w.property)⟩
  map_add' u v := by
    apply Subtype.ext
    change (Pi.single (0:ℕ) (u.val.val+v.val.val) : ℕ → Ambient μ) = _
    exact Pi.single_add _ _ _
  map_smul' c u := by
    apply Subtype.ext
    change (Pi.single (0:ℕ) (c • u.val.val) : ℕ → Ambient μ) = _
    exact Pi.single_smul _ _ _

theorem representative_sum (w : level hcf.1 d) :
    (sumSeries hμ hcf (representative hμ hcf d w)).val = w.val.val := by
  change (∑' i : ℕ, (Pi.single (0:ℕ) w.val.val : ℕ → Ambient μ) i) = _
  rw [tsum_eq_single (0:ℕ) (fun i hi => Pi.single_eq_of_ne hi _),Pi.single_eq_same]

theorem representative_read (e : ℝ) (w : level hcf.1 d) :
    (reading hcf.1 e (sumSeries hμ hcf (representative hμ hcf d w))).val =
      component hcf.1 e w.val := by
  have h := reading_spec hcf.1 e (sumSeries hμ hcf (representative hμ hcf d w))
  rw [representative_sum] at h
  have he := h.unique (coordinate_local hμ hcf e one_pos (below_inside μ w.val.property))
  have hh : shell hcf.1 1 w.val.val = w.val := by simpa using shell_at hcf.1 1 w.val
  rw [he,coordinate_apply,Real.one_rpow,one_smul,hh]

theorem representative_self (w : level hcf.1 d) :
    reading hcf.1 d (sumSeries hμ hcf (representative hμ hcf d w)) = w := by
  apply Subtype.ext
  rw [representative_read,component_self hcf.1 ((mem_level_iff hμ hcf).mp w.property)]

theorem representative_other (hne : e ≠ d) (w : level hcf.1 d) :
    reading hcf.1 e (sumSeries hμ hcf (representative hμ hcf d w)) = 0 := by
  apply Subtype.ext
  rw [representative_read,component_other hμ hcf ((mem_level_iff hμ hcf).mp w.property) hne]
  rfl

end UniqueCFT.Radial
end
