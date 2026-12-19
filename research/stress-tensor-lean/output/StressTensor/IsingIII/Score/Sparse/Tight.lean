module

public import StressTensor.IsingIII.Score.Sparse.Union
public import Mathlib.MeasureTheory.Measure.Tight
import StressTensor.Contact.Test
import StressTensor.Template

/-! Tightness on the full positive mesh range. At small meshes the mass
is concentrated at zero. Above each positive threshold a common finite
set contains all active sites, and mean-one weights give a uniform
first moment on that part of the family. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score.Sparse

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Contact (physicalBox mem_physicalBox physical_norm)
open scoped Topology

variable {H : Point 2 → Tensor} {δ : ℝ}

private theorem common_sites (hH : HasCompactSupport H) (hδ : 0 < δ) :
    ∃ D : Finset Site, ∀ a ≥ δ, ∀ x ∉ D, H (latticePoint a x) = 0 := by
  obtain ⟨R, hR⟩ := hH.isCompact.isBounded.exists_norm_le
  refine ⟨physicalBox R δ, fun a ha x hx => by_contra fun he => hx ?_⟩
  apply mem_physicalBox hδ
  refine le_trans ?_ (hR _ (subset_tsupport H he))
  rw [physical_norm hδ, physical_norm (hδ.trans_le ha)]
  exact mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)

private theorem entry_bound (ℓ : ℝ × ℝ) (hH : IsTensorTest H) (x : Site) :
    ∃ B : ℝ, ∀ (y : Point 2) (σ : SpinConfiguration),
      |contract (latticeTensor ℓ σ x) (H y)| ≤ B := by
  let F (z : Point 2 × SpinConfiguration) := contract (latticeTensor ℓ z.2 x) (H z.1)
  have hc : Continuous F := by
    unfold F contract
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_entry ℓ x i j).comp continuous_snd).mul
        ((hH.2.2 i j).continuous.comp continuous_fst)
  obtain ⟨C, hC⟩ := (hH.1.isCompact.prod isCompact_univ).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max 0 C, fun y σ => ?_⟩
  by_cases hy : H y = 0
  · simp [hy, contract]
  exact (hC (y, σ) ⟨subset_tsupport H hy, Set.mem_univ σ⟩).trans (le_max_right _ _)

/-- The first absolute moment is uniformly bounded for all meshes bounded
away from zero, with no upper bound on the weights. -/
theorem first_moment_above (ν : CriticalState) (ℓ : ℝ × ℝ) {r : ℝ → ℕ} {W : Weight}
    (hW : IsLocalWeight r W) (hmean : ∀ a x, (∫ σ, W a σ x ∂ν.val.toMeasure) = 1)
    (H : Point 2 → Tensor) (hH : IsTensorTest H) (hδ : 0 < δ) :
    ∃ M : ℝ, ∀ a ≥ δ, (∫ σ, |tested ℓ W H a σ| ∂ν.val.toMeasure) ≤ M := by
  obtain ⟨D, hD⟩ := common_sites hH.1 hδ
  choose B hB using entry_bound ℓ hH
  refine ⟨∑ x ∈ D, B x, fun a ha => ?_⟩
  have hI (x : Site) (_ : x ∈ D) :
      Integrable (fun σ => W a σ x * B x) ν.val.toMeasure :=
    ((hW.continuous a x).integrable_of_hasCompactSupport (.of_compactSpace _)).mul_const _
  have hT : Integrable (tested ℓ W H a) ν.val.toMeasure :=
    (hW.continuous_tested ℓ (hδ.trans_le ha) hH.1).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  calc
    _ ≤ ∫ σ, ∑ x ∈ D, W a σ x * B x ∂ν.val.toMeasure := by
      refine integral_mono hT.abs (integrable_finsetSum D hI) (fun σ => ?_)
      change |tested ℓ W H a σ| ≤ _
      rw [tested, tsum_eq_sum (s := D) (fun x hx => by simp [hD a ha x hx, contract])]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [template, contract_smul_left, abs_mul, abs_of_nonneg (hW.nonneg a σ x)]
      exact mul_le_mul_of_nonneg_left (hB x _ σ) (hW.nonneg a σ x)
    _ = _ := by
      rw [integral_finsetSum D hI]
      simp only [integral_mul_const, hmean, one_mul]

/-- One compact interval works simultaneously for every positive mesh,
including those outside the eventual vanishing regime. -/
theorem tight_all (ν : CriticalState) (ℓ : ℝ × ℝ) {r : ℝ → ℕ} {W : Weight}
    (hW : IsLocalWeight r W) (hmean : ∀ a x, (∫ σ, W a σ x ∂ν.val.toMeasure) = 1)
    (hv : Vanishes ν ℓ W) (H : Point 2 → Tensor) (hH : IsTensorTest H) :
    IsTightMeasureSet (Set.range fun a : Set.Ioi (0 : ℝ) =>
      Measure.map (tested ℓ W H a.val) ν.val.toMeasure) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
  by_cases htop : ε = ⊤
  · exact ⟨∅, isCompact_empty, fun _ _ => htop.symm ▸ le_top⟩
  have he := ENNReal.toReal_pos hε.ne' htop
  obtain ⟨δ, hδ, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hv H hH.1).eventually_le_const he)
  obtain ⟨M, hM⟩ := first_moment_above ν ℓ hW hmean H hH hδ
  obtain ⟨L, hL⟩ := exists_gt (max 0 (M / ε.toReal))
  obtain ⟨hL, hML⟩ := max_lt_iff.mp hL
  refine ⟨Set.Icc (-L) L, isCompact_Icc, ?_⟩
  rintro _ ⟨a, rfl⟩
  rw [Measure.map_apply (hW.measurable_tested ℓ a.property hH.1)
    isCompact_Icc.measurableSet.compl]
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) htop).mp
  have hout {σ : SpinConfiguration}
      (hσ : σ ∈ tested ℓ W H a.val ⁻¹' (Set.Icc (-L) L)ᶜ) : L < |tested ℓ W H a.val σ| :=
    lt_of_not_ge fun h => hσ (abs_le.mp h)
  rcases lt_or_ge a.val δ with ha | ha
  · refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      (show ν.val.toMeasure.real {σ | tested ℓ W H a.val σ ≠ 0} ≤ ε.toReal from
        hsmall ⟨a.property, ha⟩)
    intro σ hσ
    exact abs_pos.mp (hL.trans (hout hσ))
  have hT : Integrable (tested ℓ W H a.val) ν.val.toMeasure :=
    (hW.continuous_tested ℓ a.property hH.1).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hb := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    hT.abs L
  refine (measureReal_mono (s₂ := {σ | L ≤ |tested ℓ W H a.val σ|})
    (fun _ hσ => (hout hσ).le) (measure_ne_top _ _)).trans ?_
  exact (mul_le_mul_iff_right₀ hL).mp
    (hb.trans ((hM a.val ha).trans ((div_lt_iff₀ he).mp hML).le))

end StressTensor.IsingIII.Score.Sparse
end
