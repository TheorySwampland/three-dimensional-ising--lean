module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! The positive transverse mass shell of the delayed Yukawa kernel in (A15). -/

@[expose] public section

noncomputable section

namespace NonzeroQFT

open MeasureTheory Set
open scoped ENNReal

/-- Energy on the mass-`m` shell above a transverse momentum. -/
def yukawaEnergy (m : ℝ) (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (‖k‖ ^ 2 + m ^ 2)

/-- The shell weight includes the inverse Fourier factor for two transverse dimensions. -/
def yukawaShellWeight (m A : ℝ) (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-A * yukawaEnergy m k) / (2 * yukawaEnergy m k * (2 * Real.pi) ^ 2)

/-- Push forward the weighted Lebesgue measure to the graph of the energy. -/
def yukawaShellMeasure (m A : ℝ) : Measure (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  (volume.withDensity fun k => ENNReal.ofReal (yukawaShellWeight m A k)).map
    (fun k => (yukawaEnergy m k, k))

theorem continuous_yukawaEnergy (m : ℝ) : Continuous (yukawaEnergy m) := by
  unfold yukawaEnergy
  fun_prop

theorem norm_le_yukawaEnergy (m : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    ‖k‖ ≤ yukawaEnergy m k := by
  unfold yukawaEnergy
  rw [Real.le_sqrt (norm_nonneg _) (by positivity)]
  linarith [sq_nonneg m]

theorem abs_le_yukawaEnergy (m : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    |m| ≤ yukawaEnergy m k := by
  unfold yukawaEnergy
  rw [Real.le_sqrt (abs_nonneg _) (by positivity), sq_abs]
  linarith [sq_nonneg ‖k‖]

theorem yukawaEnergy_pos {m : ℝ} (hm : 0 < m) (k : EuclideanSpace ℝ (Fin 2)) :
    0 < yukawaEnergy m k :=
  hm.trans_le (by simpa only [abs_of_pos hm] using abs_le_yukawaEnergy m k)

@[simp] theorem yukawaEnergy_zero (m : ℝ) : yukawaEnergy m 0 = |m| := by
  simp [yukawaEnergy, Real.sqrt_sq_eq_abs]

theorem yukawaShellWeight_pos {m : ℝ} (hm : 0 < m) (A : ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) : 0 < yukawaShellWeight m A k := by
  have := yukawaEnergy_pos hm k
  unfold yukawaShellWeight
  positivity

theorem continuous_yukawaShellWeight {m : ℝ} (hm : 0 < m) (A : ℝ) :
    Continuous (yukawaShellWeight m A) := by
  unfold yukawaShellWeight
  refine Continuous.div ?_ ?_ (fun k => ?_)
  · exact (continuous_const.mul (continuous_yukawaEnergy m)).rexp
  · exact (continuous_const.mul (continuous_yukawaEnergy m)).mul continuous_const
  · have := yukawaEnergy_pos hm k
    positivity

theorem yukawaShellWeight_le {m A : ℝ} (hm : 0 < m) (hA : 0 ≤ A)
    (k : EuclideanSpace ℝ (Fin 2)) :
    yukawaShellWeight m A k ≤ (2 * m * (2 * Real.pi) ^ 2)⁻¹ := by
  have hk : m ≤ yukawaEnergy m k := by
    simpa only [abs_of_pos hm] using abs_le_yukawaEnergy m k
  have hpos : 0 < 2 * m * (2 * Real.pi) ^ 2 := by positivity
  have hden : 2 * m * (2 * Real.pi) ^ 2 ≤ 2 * yukawaEnergy m k * (2 * Real.pi) ^ 2 := by
    gcongr
  unfold yukawaShellWeight
  calc
    _ ≤ 1 / (2 * yukawaEnergy m k * (2 * Real.pi) ^ 2) := by
      apply div_le_div_of_nonneg_right _ (hpos.le.trans hden)
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA) (yukawaEnergy_pos hm k).le
    _ ≤ _ := by simpa only [one_div] using inv_anti₀ hpos hden

theorem yukawaShellMeasure_apply (m A : ℝ)
    {s : Set (ℝ × EuclideanSpace ℝ (Fin 2))} (hs : MeasurableSet s) :
    yukawaShellMeasure m A s =
      ∫⁻ k in (fun k => (yukawaEnergy m k, k)) ⁻¹' s,
        ENNReal.ofReal (yukawaShellWeight m A k) := by
  have hgraph : Measurable (fun k => (yukawaEnergy m k, k)) :=
    ((continuous_yukawaEnergy m).prodMk continuous_id).measurable
  rw [yukawaShellMeasure, Measure.map_apply hgraph hs, withDensity_apply _ (hgraph hs)]

theorem ae_yukawaShellMeasure_energy {m : ℝ} (A : ℝ) :
    ∀ᵐ q ∂yukawaShellMeasure m A, q.1 = yukawaEnergy m q.2 := by
  rw [ae_iff]
  have hclosed : IsClosed {q : ℝ × EuclideanSpace ℝ (Fin 2) | q.1 = yukawaEnergy m q.2} :=
    isClosed_eq continuous_fst ((continuous_yukawaEnergy m).comp continuous_snd)
  have hbad : MeasurableSet {q : ℝ × EuclideanSpace ℝ (Fin 2) | ¬q.1 = yukawaEnergy m q.2} :=
    hclosed.measurableSet.compl
  rw [yukawaShellMeasure_apply m A hbad]
  have : (fun k => (yukawaEnergy m k, k)) ⁻¹'
      {q : ℝ × EuclideanSpace ℝ (Fin 2) | ¬q.1 = yukawaEnergy m q.2} = ∅ := by
    ext k
    simp
  simp [this]

/-- Every open neighborhood of a point of the positive-mass shell has positive measure. -/
theorem yukawaShellMeasure_pos_of_mem_open {m : ℝ} (hm : 0 < m) (A : ℝ)
    {s : Set (ℝ × EuclideanSpace ℝ (Fin 2))} (hs : IsOpen s)
    {k : EuclideanSpace ℝ (Fin 2)} (hk : (yukawaEnergy m k, k) ∈ s) :
    0 < yukawaShellMeasure m A s := by
  rw [yukawaShellMeasure_apply m A hs.measurableSet]
  let U := (fun p => (yukawaEnergy m p, p)) ⁻¹' s
  have hU : IsOpen U := hs.preimage ((continuous_yukawaEnergy m).prodMk continuous_id)
  have hvol : volume U ≠ 0 := (hU.measure_pos volume ⟨k, hk⟩).ne'
  have hmeas := ((continuous_yukawaShellWeight hm A).measurable.ennreal_ofReal :
    Measurable fun p => ENNReal.ofReal (yukawaShellWeight m A p))
  apply pos_iff_ne_zero.mpr
  intro hzero
  have hae := (lintegral_eq_zero_iff hmeas).mp hzero
  apply hvol
  have hfalse : ∀ᵐ p : EuclideanSpace ℝ (Fin 2) ∂volume.restrict U, False :=
    hae.mono fun p hp => (yukawaShellWeight_pos hm A p).not_ge (ENNReal.ofReal_eq_zero.mp hp)
  have huniv : {p : EuclideanSpace ℝ (Fin 2) | ¬False} = Set.univ := by simp
  rwa [ae_iff, huniv, Measure.restrict_apply_univ] at hfalse

/-- The rest point belongs to the support of the delayed positive-mass shell. -/
theorem yukawaShellMeasure_rest_mem_support {m : ℝ} (hm : 0 < m) (A : ℝ) :
    (m, 0) ∈ (yukawaShellMeasure m A).support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨s, hsU, hs, hmem⟩ := mem_nhds_iff.mp hU
  exact (yukawaShellMeasure_pos_of_mem_open hm A hs (k := 0)
    (by simpa only [yukawaEnergy_zero, abs_of_pos hm] using hmem)).trans_le (measure_mono hsU)

/-- For a sufficiently small positive mass, a nonzero portion of the shell has small
energy and transverse momentum. This is the support fact used to remove the regulator. -/
theorem yukawaShellMeasure_pos_near_origin {m δ : ℝ} (hm : 0 < m) (hδ : m < δ) (A : ℝ) :
    0 < yukawaShellMeasure m A {q | q.1 < δ ∧ ‖q.2‖ < δ} := by
  apply yukawaShellMeasure_pos_of_mem_open hm A
    ((isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)) (k := 0)
  simp [abs_of_pos hm, hδ, hm.trans hδ]

end NonzeroQFT
