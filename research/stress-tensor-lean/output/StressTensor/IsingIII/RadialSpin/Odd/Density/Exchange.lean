module

public import StressTensor.IsingIII.RadialSpin.Odd.Density.Product
public import StressTensor.Color.Reading
public import StressTensor.Shear.Matrix.Pair
public import UniqueCFT.Analysis.Signed.Clip
import UniqueCFT.Conformal.Radial.ProductExchange

/-! Magnetic products at finite radius. Radius exchange holds against
an arbitrary square-integrable exterior reading by truncating that
reading while preserving every exterior measurability condition. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Density

open Filter MeasureTheory UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Shear.Element (point point_bounded point_inside point_pair)
open UniqueCFT.Signed (clip clip_bound clip_abs tendsto_clip)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r s : ℝ} {n : ℕ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)
    {u : Space μ} {F : Ambient μ} {y : Config 2 n}

theorem clip_continuous (k : ℕ) : Continuous (clip k) := by
  unfold clip
  fun_prop

theorem clip_reading (F : Ambient μ) (k : ℕ) :
    Color.BoundedReading μ (fun ω => clip k (F ω)) :=
  ⟨(clip_continuous k).comp_aestronglyMeasurable (Lp.aestronglyMeasurable F),
    k, Nat.cast_nonneg k, .of_forall fun ω => clip_bound k (F ω)⟩

theorem clip_pair_limit (F : Ambient μ) {G : TemperedField → ℝ} (hG : MemLp G 2 μ.toMeasure) :
    Tendsto (fun k => ∫ ω, clip k (F ω) * G ω ∂μ.toMeasure) atTop
      (𝓝 (∫ ω, F ω * G ω ∂μ.toMeasure)) := by
  have hi : Integrable (fun ω => F ω * G ω) μ.toMeasure := (Lp.memLp F).integrable_mul hG
  refine tendsto_integral_of_dominated_convergence _ (fun k =>
    (clip_reading F k).measurable.mul hG.aestronglyMeasurable) hi.abs ?_ ?_
  · intro k
    refine .of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (clip_abs k _) (abs_nonneg _)
  exact .of_forall fun ω => (tendsto_clip (F ω)).mul_const (G ω)

private theorem exchange_bounded (hu : Mode hcf.1 Δ u)
    (hs' : 0 < s) (hsr : s ≤ r) (hd : ∀ i j, i ≠ j → 2 * r ≤ radius (y i - y j))
    {W : TemperedField → ℝ} (hw : Color.BoundedReading μ W)
    (hl : ∀ i, AEStronglyMeasurable[localField (outsideAt (y i) r)] W μ.toMeasure) :
    (∫ ω, W ω * ∏ i, point hμ hcf.1 u (y i) s ω ∂μ.toMeasure) =
      ∫ ω, W ω * ∏ i, point hμ hcf.1 u (y i) r ω ∂μ.toMeasure := by
  let X := hw.memLp.toLp W
  let f (t : ℝ) : Option (Fin n) → Ambient μ
    | none => X
    | some i => point hμ hcf.1 u (y i) t
  let V : Option (Fin n) → Set (Point 2)
    | none => Set.univ
    | some i => outsideAt (y i) r
  have hb (t : ℝ) (i) : Bounded (f t i) := by
    cases i with
    | none =>
      obtain ⟨C, _, hC⟩ := hw.bound
      refine ⟨C, ?_⟩
      filter_upwards [hw.memLp.coeFn_toLp, hC] with ω he h
      exact (congrArg abs he).trans_le h
    | some i => exact point_bounded hμ hcf.1 hu (y i) t
  have hlocal {t : ℝ} (ht : 0 < t) (htr : t ≤ r) (i j) (hij : i ≠ j) :
      f t j ∈ localSpace μ (V i) := by
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j => exact localSpace_mono μ (Set.subset_univ _) (point_inside hμ hcf.1 u _ ht)
    | some i =>
      cases j with
      | none =>
        exact mem_lpMeas_iff_aestronglyMeasurable.mpr
          ((hl i).congr hw.memLp.coeFn_toLp.symm)
      | some j =>
        have he : r + t ≤ radius (y i - y j) :=
          (add_le_add le_rfl htr).trans (by rw [← two_mul]; exact hd i j fun h => hij (congrArg some h))
        exact localSpace_mono μ (separated_ball he) (point_inside hμ hcf.1 u _ ht)
  have hm (t : ℝ) : integralProduct (f t) =
      ∫ ω, W ω * ∏ i, point hμ hcf.1 u (y i) t ω ∂μ.toMeasure := by
    unfold integralProduct
    apply integral_congr_ae
    filter_upwards [hw.memLp.coeFn_toLp] with ω he
    rw [Fintype.prod_option]
    exact congrArg (· * ∏ i, point hμ hcf.1 u (y i) t ω) he
  rw [← hm, ← hm]
  refine integralProduct_exchange (U := V) (hb _) (hb _) (hlocal hs' hsr)
    (hlocal (hs'.trans_le hsr) le_rfl) ?_
  rintro (_ | i) G hG
  · rfl
  exact point_pair hμ hcf hu hs' hsr hG

/-- Shrinking every point sphere preserves the pairing when their large
interiors are disjoint and the test is exterior to each large sphere. -/
theorem exchange (hu : Mode hcf.1 Δ u) (hs' : 0 < s) (hsr : s ≤ r)
    (hd : ∀ i j, i ≠ j → 2 * r ≤ radius (y i - y j))
    (hl : ∀ i, F ∈ localSpace μ (outsideAt (y i) r)) :
    (∫ ω, F ω * ∏ i, point hμ hcf.1 u (y i) s ω ∂μ.toMeasure) =
      ∫ ω, F ω * ∏ i, point hμ hcf.1 u (y i) r ω ∂μ.toMeasure := by
  refine tendsto_nhds_unique (clip_pair_limit F (product_memLp hμ hcf.1 hu y s))
    ((clip_pair_limit F (product_memLp hμ hcf.1 hu y r)).congr fun k => ?_)
  exact (exchange_bounded hμ hcf hu hs' hsr hd (clip_reading F k) fun i =>
    (clip_continuous k).comp_aestronglyMeasurable
      (mem_lpMeas_iff_aestronglyMeasurable.mp (hl i))).symm

end StressTensor.IsingIII.RadialSpin.Odd.Density
end
