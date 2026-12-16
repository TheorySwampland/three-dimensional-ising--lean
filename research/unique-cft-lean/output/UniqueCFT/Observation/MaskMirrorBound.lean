module

public import UniqueCFT.Observation.MaskMirrorSignal
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! A bounded spin configuration gives an L² signal in each local
observation window. No regularity of the sampled configuration is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling

open MeasureTheory

theorem isCompact_window (r : ℝ) (M : ℕ) (z : Index) : IsCompact (Window r M z) := by
  have he : Window r M z = Set.univ.pi (fun i => Set.Icc (center r z i - M * r)
      (center r z i + M * r)) := by
    ext x
    simp only [Window, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Icc,
      abs_le]
    apply forall_congr'
    intro i
    constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith
  rw [he]
  exact isCompact_univ_pi fun _ => isCompact_Icc

instance (r : ℝ) (M : ℕ) (z : Index) : IsFiniteMeasure (windowMeasure r M z) := by
  unfold windowMeasure
  exact isFiniteMeasure_restrict.mpr (isCompact_window r M z).measure_lt_top.ne

theorem measurable_chartSignal (R : ℕ) (Δ : ℝ) (z b : Space) (σ : Index → ℝ) :
    Measurable (chartSignal R Δ z b σ) := by
  have hσ := measurable_of_countable σ
  have hs : Measurable (sampleSite R) := Measurable.of_eval fun _ => by
    unfold sampleSite sampleLabel evenIndex
    fun_prop
  have hd : Measurable (centeredDenom z b) := by
    unfold centeredDenom specialDenom sqLength dotProduct
    fun_prop
  have hm : Measurable (centeredMap z b) := by
    unfold centeredMap specialMap specialDenom sqLength dotProduct
    fun_prop
  exact (hd.pow_const _).mul (hσ.comp (hs.comp hm))

variable {N M K : ℕ} {s : Scale} {Δ B : ℝ} {b : Space} {σ : Index → ℝ}

theorem chartSignal_memLp (hN : s.N = N) (hM : s.M = M)
    (hL : layerRadius K = s.L) (hsmall : s.h * s.L ≤ 1 / 8)
    (R : ℕ) (hb : sqLength b = s.h ^ 2) (p : ↥(grid N K))
    (hΔ : 0 ≤ Δ) (hσ : ∀ i, |σ i| ≤ B) :
    MemLp (chartSignal R Δ (center (width N p.val.1) p.val.2) b σ)
      2 (windowMeasure (width N p.val.1) M p.val.2) := by
  refine MemLp.of_bound (measurable_chartSignal _ _ _ _ _).aestronglyMeasurable
    ((1 / 2 : ℝ) ^ (-Δ) * B) ?_
  have hw : M * width N p.val.1 ≤ s.L := by
    rw [mul_comm, ← hM]
    exact width_mul_le hN hL p
  filter_upwards [ae_restrict_mem (measurableSet_window _ _ _)] with x hx
  have hz : ∀ i, |(x - center (width N p.val.1) p.val.2) i| ≤ s.L :=
    fun i => (hx i).trans hw
  have hd : 1 / 2 ≤ centeredDenom (center (width N p.val.1) p.val.2) b x :=
    specialDenom_lower s.hh.le s.L_pos.le hsmall hb (sqLength_le_three hz)
  have hp : 0 ≤ centeredDenom (center (width N p.val.1) p.val.2) b x := by linarith
  rw [Real.norm_eq_abs, chartSignal, abs_mul, abs_of_nonneg (Real.rpow_nonneg hp _)]
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (by norm_num) hd (neg_nonpos.mpr hΔ))
    (hσ _) (abs_nonneg _) (by positivity)

end UniqueCFT.Observation.Tiling
end
