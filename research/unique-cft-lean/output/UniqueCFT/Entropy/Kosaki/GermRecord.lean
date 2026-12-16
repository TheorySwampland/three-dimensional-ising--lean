module

public import UniqueCFT.Entropy.Kosaki.GermLabel
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith

/-! A finite record on the common coupling. Its prediction space has
an orthogonal projection, and bounded inputs have uniformly bounded
representatives as functions of the record, including on null atoms. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter MeasureTheory Submodule
open scoped Topology RealInnerProductSpace

variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {z : Ω → A}

theorem record_memLp (μ : Measure Ω) [IsFiniteMeasure μ] (hz : Measurable z) (g : A → ℝ) :
    MemLp (fun ω => g (z ω)) 2 μ :=
  MemLp.of_bound ((measurable_of_finite g).comp hz).aestronglyMeasurable
    (∑ a, ‖g a‖) (ae_of_all _ fun ω =>
      Finset.single_le_sum (fun _ _ => norm_nonneg (_ : ℝ)) (Finset.mem_univ (z ω)))

def recordMap (μ : Measure Ω) [IsFiniteMeasure μ] (hz : Measurable z) :
    (A → ℝ) →ₗ[ℝ] Lp ℝ 2 μ where
  toFun g := (record_memLp μ hz g).toLp _
  map_add' g h := MemLp.toLp_add (record_memLp μ hz g) (record_memLp μ hz h)
  map_smul' c g := MemLp.toLp_const_smul c (record_memLp μ hz g)

abbrev recordSpace (μ : Measure Ω) [IsFiniteMeasure μ] (hz : Measurable z) :=
  (recordMap μ hz).range

theorem recordMap_ae (μ : Measure Ω) [IsFiniteMeasure μ] (hz : Measurable z) (g : A → ℝ) :
    recordMap μ hz g =ᵐ[μ] fun ω => g (z ω) :=
  (record_memLp μ hz g).coeFn_toLp

theorem recordSpace_read (hz : Measurable z) (f : Lp ℝ 2 μ) (hf : f ∈ recordSpace μ hz) :
    ∃ g : A → ℝ, f =ᵐ[μ] fun ω => g (z ω) := by
  obtain ⟨g, rfl⟩ := hf
  exact ⟨g, recordMap_ae μ hz g⟩

private theorem clip_dist {x y C : ℝ} (hx : |x| ≤ C) :
    |x - min C (max (-C) y)| ≤ |x - y| := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  rcases le_total (-C) y with h | h
  · rw [max_eq_right h]
    rcases le_total C y with h' | h'
    · rw [min_eq_left h', abs_of_nonpos (sub_nonpos.mpr hu),
        abs_of_nonpos (sub_nonpos.mpr (hu.trans h'))]
      linarith
    · rw [min_eq_right h']
  · rw [max_eq_left h, min_eq_right (hl.trans hu), abs_of_nonneg (sub_nonneg.mpr hl),
      abs_of_nonneg (sub_nonneg.mpr (h.trans hl))]
    linarith

/-- Clipping any representative cannot increase the residual norm.
Uniqueness of the orthogonal projection then gives the bounded version. -/
theorem record_projection_bounded (hz : Measurable z) (f : Lp ℝ 2 μ)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ᵐ ω ∂μ, |f ω| ≤ C) :
    ∃ g : A → ℝ, (∀ a, |g a| ≤ C) ∧
      (recordSpace μ hz).starProjection f =ᵐ[μ] fun ω => g (z ω) := by
  let P := recordSpace μ hz
  let y := P.starProjection f
  obtain ⟨g, hg⟩ := recordSpace_read hz y (P.starProjection_apply_mem f)
  let b (a : A) := min C (max (-C) (g a))
  let w := recordMap μ hz b
  have hb : ∀ a, |b a| ≤ C := fun a =>
    abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
  have hw : w ∈ P := ⟨b, rfl⟩
  have hle : ‖f - w‖ ≤ ‖f - y‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hf, hg, recordMap_ae μ hz b, Lp.coeFn_sub f w, Lp.coeFn_sub f y]
      with ω hω h₁ h₂ h₃ h₄
    change w ω = _ at h₂
    rw [h₃, h₄, Pi.sub_apply, Pi.sub_apply, h₁, h₂, Real.norm_eq_abs, Real.norm_eq_abs]
    exact clip_dist hω
  have ho : ⟪f - y, y - w⟫ = 0 :=
    starProjection_inner_eq_zero f _ (P.sub_mem (P.starProjection_apply_mem f) hw)
  have h := norm_add_sq_real (f - y) (y - w)
  rw [sub_add_sub_cancel, ho, mul_zero, add_zero] at h
  have hzero : ‖y - w‖ = 0 := by
    nlinarith only [h, pow_le_pow_left₀ (norm_nonneg _) hle 2]
  have he : y = w := sub_eq_zero.mp (norm_eq_zero.mp hzero)
  refine ⟨b, hb, ?_⟩
  change y =ᵐ[μ] fun ω => b (z ω)
  rw [he]
  exact recordMap_ae μ hz b

end UniqueCFT.Entropy.Kosaki
end
