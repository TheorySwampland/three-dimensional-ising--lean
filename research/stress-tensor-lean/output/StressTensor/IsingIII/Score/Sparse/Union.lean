module

public import StressTensor.IsingIII.Score.Sparse.Definition
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import StressTensor.Agreement.Sum
import StressTensor.Contact.Test
import StressTensor.Template
import Mathlib.Tactic.Positivity

/-! A compact window meets at most order `a⁻³` sites. A fourth-power
bound at each site then makes the whole tested observable exactly zero
outside an event of probability at most order `a`. No regularity of
the window beyond compact support is required. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score.Sparse

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Contact (physicalBox mem_physicalBox)
open scoped Topology

variable {W : Weight} {H : Point 2 → Tensor} {a : ℝ} {r : ℝ → ℕ}

private theorem enclosing_box (hH : HasCompactSupport H) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ a : ℝ, 0 < a → ∀ x ∉ physicalBox R a, H (latticePoint a x) = 0 := by
  obtain ⟨R, hR⟩ := hH.isCompact.isBounded.exists_norm_le
  refine ⟨max 0 R, le_max_left _ _, fun a ha x hx => by_contra fun he => hx ?_⟩
  exact mem_physicalBox ha ((hR _ (subset_tsupport H he)).trans (le_max_right _ _))

private theorem tested_sum (ℓ : ℝ × ℝ) (W : Weight) {D : Finset Site}
    (hD : ∀ x ∉ D, H (latticePoint a x) = 0) (σ : SpinConfiguration) :
    tested ℓ W H a σ = ∑ x ∈ D, W a σ x *
      contract (H (latticePoint a x)) (latticeTensor ℓ σ x) := by
  rw [tested, tsum_eq_sum (s := D) (fun x hx => by simp [hD x hx, contract])]
  exact Finset.sum_congr rfl fun x _ => by
    rw [template, contract_smul_left, contract_comm]

/-- Compact testing gives a continuous spin observable at every positive mesh. -/
theorem IsLocalWeight.continuous_tested (hW : IsLocalWeight r W) (ℓ : ℝ × ℝ)
    (ha : 0 < a) (hH : HasCompactSupport H) : Continuous (tested ℓ W H a) := by
  obtain ⟨R, _, hR⟩ := enclosing_box hH
  rw [funext (tested_sum ℓ W (hR a ha))]
  exact continuous_finsetSum _ fun x _ => (hW.continuous a x).mul (continuous_contract ℓ x _)

theorem IsLocalWeight.measurable_tested (hW : IsLocalWeight r W) (ℓ : ℝ × ℝ)
    (ha : 0 < a) (hH : HasCompactSupport H) : Measurable (tested ℓ W H a) :=
  (hW.continuous_tested ℓ ha hH).measurable

/-- The union bound is uniform in the values of the weight on its active set. -/
theorem tested_probability_le_of_rare (ν : CriticalState) (ℓ : ℝ × ℝ) {W : Weight}
    (h : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x : Site, ν.val.toMeasure.real {σ | W a σ x ≠ 0} ≤ a ^ 4)
    (H : Point 2 → Tensor) (hH : HasCompactSupport H) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ),
      ν.val.toMeasure.real {σ | tested ℓ W H a σ ≠ 0} ≤ C * a := by
  obtain ⟨R, hR, hD⟩ := enclosing_box hH
  refine ⟨(2 * R + 1) ^ 3, by positivity, ?_⟩
  filter_upwards [h, Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with a hw ha
  let active (x : Site) := {σ | W a σ x ≠ 0}
  have hs : {σ | tested ℓ W H a σ ≠ 0} ⊆ ⋃ x ∈ physicalBox R a, active x := by
    intro σ hσ
    by_contra hn
    apply hσ
    rw [tested_sum ℓ W (hD a ha.1)]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hz : W a σ x = 0 := by_contra fun he => hn (Set.mem_iUnion₂.mpr ⟨x, hx, he⟩)
    rw [hz, zero_mul]
  calc
    _ ≤ ν.val.toMeasure.real (⋃ x ∈ physicalBox R a, active x) :=
      measureReal_mono hs (measure_ne_top _ _)
    _ ≤ ∑ x ∈ physicalBox R a, ν.val.toMeasure.real (active x) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _x ∈ physicalBox R a, a ^ 4 := Finset.sum_le_sum fun x _ => hw x
    _ = ((physicalBox R a).card : ℝ) * a ^ 3 * a := by
      rw [Finset.sum_const, nsmul_eq_mul, pow_succ a 3, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Agreement.physical_box_volume ha.1 ha.2.le hR) ha.1.le

/-- A fourth-power rarity bound suffices for exact vanishing in probability. -/
theorem vanishes_of_rare (ν : CriticalState) (ℓ : ℝ × ℝ) {W : Weight}
    (h : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x : Site, ν.val.toMeasure.real {σ | W a σ x ≠ 0} ≤ a ^ 4) :
    Vanishes ν ℓ W := by
  intro H hH
  obtain ⟨C, _, hC⟩ := tested_probability_le_of_rare ν ℓ h H hH
  have ht : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) hC ?_
  simpa only [mul_zero] using ht.const_mul C

variable {ν : CriticalState} {ℓ : ℝ × ℝ}

/-- Exact vanishing implies convergence in measure at every positive tolerance. -/
theorem Vanishes.tendstoInMeasure (hv : Vanishes ν ℓ W) (H : Point 2 → Tensor)
    (hH : HasCompactSupport H) :
    TendstoInMeasure ν.val.toMeasure (tested ℓ W H) (𝓝[>] (0 : ℝ)) 0 := by
  refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε =>
    squeeze_zero (fun _ => measureReal_nonneg) (fun a => measureReal_mono ?_) (hv H hH)
  intro σ hσ he
  change ε ≤ ‖tested ℓ W H a σ - 0‖ at hσ
  rw [he, sub_zero, norm_zero] at hσ
  exact hε.not_ge hσ

/-- The mass of the singleton zero tends to one. -/
theorem Vanishes.probability_zero (hv : Vanishes ν ℓ W) (hW : IsLocalWeight r W)
    (H : Point 2 → Tensor) (hH : HasCompactSupport H) :
    Tendsto (fun a => ν.val.toMeasure.real {σ | tested ℓ W H a σ = 0})
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub (hv H hH)
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hm : MeasurableSet {σ | tested ℓ W H a σ = 0} :=
    measurableSet_eq_fun (hW.measurable_tested ℓ ha hH) measurable_const
  change 1 - ν.val.toMeasure.real {σ | tested ℓ W H a σ = 0}ᶜ = _
  rw [probReal_compl_eq_one_sub hm, sub_sub_cancel]

end StressTensor.IsingIII.Score.Sparse
end
