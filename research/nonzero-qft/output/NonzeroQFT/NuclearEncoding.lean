module

public import NonzeroQFT.Compactness
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.MetricSpace.PiNat

/-! A radius and a compact cube of normalized lattice-field coordinates. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

/-- A bound for all rescaled coordinates is stored alongside a point of the unit cube. -/
abbrev RadiusCube := ℝ≥0 × (ℕ → Set.Icc (-1 : ℝ) 1)

/-- Clip normalized coordinates to define a measurable encoding even at infinite energy. -/
def radiusCubeEncode (e : ℕ → RealTest) (b : ℕ → ℝ) (E : TemperedField → ℝ≥0∞)
    (u : TemperedField) : RadiusCube :=
  ((E u).toNNReal, fun n => Set.projIcc (-1) 1 (by norm_num)
    (u (e n) / b n / (1 + (E u).toReal)))

theorem measurable_radiusCubeEncode (e : ℕ → RealTest) (b : ℕ → ℝ)
    {E : TemperedField → ℝ≥0∞} (hE : Measurable E) :
    Measurable (radiusCubeEncode e b E) := by
  refine (ENNReal.measurable_toNNReal.comp hE).prodMk (Measurable.of_eval fun n => ?_)
  apply continuous_projIcc.measurable.comp
  exact (((continuous_eval_const (e n) (F := TemperedField)).measurable.div_const _).div
    (measurable_const.add (ENNReal.measurable_toReal.comp hE)))

/-- At finite energy, the encoded coordinates exactly recover each original observable. -/
theorem radiusCubeEncode_coordinate (e : ℕ → RealTest) {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    (E : TemperedField → ℝ≥0∞) (u : TemperedField) (hfin : E u ≠ ∞)
    (hdom : ∀ n, ENNReal.ofReal (‖u (e n)‖ / b n) ≤ E u) (n : ℕ) :
    (1 + ((radiusCubeEncode e b E u).1 : ℝ)) * ((radiusCubeEncode e b E u).2 n : ℝ) * b n =
      u (e n) := by
  have hr : 0 < 1 + (E u).toReal := by positivity
  have hd := ENNReal.toReal_mono hfin (hdom n)
  rw [ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) (hb n).le)] at hd
  have hnorm : |u (e n) / b n / (1 + (E u).toReal)| ≤ 1 := by
    rw [abs_div, abs_div, abs_of_pos hr, abs_of_pos (hb n), div_le_one hr]
    simpa [Real.norm_eq_abs] using hd.trans (le_add_of_nonneg_left zero_le_one)
  dsimp only [radiusCubeEncode]
  rw [Set.projIcc_of_mem _ (abs_le.mp hnorm)]
  change (1 + (E u).toReal) * (u (e n) / b n / (1 + (E u).toReal)) * b n = _
  field_simp [hr.ne', (hb n).ne']

/-- Compact radius sublevels and a measurable section of a continuous realization suffice
to construct the pinned metric-space cutoff realization. -/
def cutoffRealizationOfRadiusCube (laws : ℕ → FieldLaw)
    (enc : TemperedField → RadiusCube) (henc : Measurable enc)
    (r : C(RadiusCube, TemperedField))
    (hrecover : ∀ j, r ∘ enc =ᵐ[(laws j).toMeasure] id)
    (C : ℝ≥0) (hmean : ∀ j, (∫⁻ u, (enc u).1 ∂(laws j).toMeasure) ≤ (C : ℝ≥0∞)) :
    CutoffRealization laws := by
  letI := PiCountable.metricSpace (F := fun _ : ℕ => Set.Icc (-1 : ℝ) 1)
  refine { Carrier := RadiusCube
           cutoff := fun j => (laws j).map enc
           realize := r
           law_eq := ?_
           energy := fun x => (x.1 : ℝ≥0∞)
           measurable_energy := ENNReal.continuous_coe.measurable.comp measurable_fst
           compact_sublevel := ?_
           bounded_energy := ⟨C, ?_⟩ }
  · intro j
    apply Subtype.ext
    change Measure.map r (Measure.map enc (laws j).toMeasure) = _
    rw [Measure.map_map r.continuous.measurable henc, Measure.map_congr (hrecover j), Measure.map_id]
    rfl
  · intro R
    exact (isCompact_Icc (a := (0 : ℝ≥0)) (b := R)).prod
      (isCompact_univ (X := ℕ → Set.Icc (-1 : ℝ) 1)) |>.of_isClosed_subset
        (isClosed_le (ENNReal.continuous_coe.comp continuous_fst) continuous_const) (by
          intro v hv
          exact ⟨⟨zero_le, ENNReal.coe_le_coe.mp hv⟩, Set.mem_univ _⟩)
  · intro j
    rw [ProbabilityMeasure.toMeasure_map, lintegral_map _ henc]
    · exact hmean j
    · exact ENNReal.continuous_coe.measurable.comp measurable_fst

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
