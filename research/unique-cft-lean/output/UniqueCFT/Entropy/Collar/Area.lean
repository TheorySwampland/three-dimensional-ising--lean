module

public import UniqueCFT.Geometry.Collar.Open
public import UniqueCFT.Entropy.Curve.Reading
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Positivity

/-! On the lattice the angular guard assignment uses exact
partitions. In the continuum each wing is open. The common random
displacement removes the discrepancy on the contracting boundary
already at each finite mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Set Metric MeasureTheory Filter Entropy Entropy.Sweep
open scoped Topology ENNReal Pointwise

variable {s r t η N M : ℝ} {S : Finset Site → ℝ}

namespace Valid

variable (h : Valid s r t η)
include h

theorem base_window : Window (base s r t η) :=
  ⟨h.base_open.measurableSet,isBounded_ball.subset h.base_ball⟩

omit h in
theorem wing_window (i : Bool) : Window (wing s r t η i) :=
  ⟨wing_measurable _ _ _ _ _,isBounded_ball.subset fun _ hz => hz.1.1⟩

theorem open_window (i : Bool) : Window (Band.openWing s r t η i) :=
  ⟨(h.wing_open i).measurableSet,isBounded_ball.subset fun _ hz => hz.1⟩

theorem closure_area : volume.real (closure (base s r t η)) = volume.real (base s r t η) := by
  let B := base s r t η
  have ht : Tendsto (fun k : ℝ => k^2 * volume.real (closure B)) (𝓝[<] 1)
      (𝓝 (volume.real (closure B))) := by
    have he : Continuous (fun k : ℝ => k^2 * volume.real (closure B)) := by fun_prop
    simpa only [one_pow,one_mul] using (he.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Iio 1))
  apply le_antisymm _ (measureReal_mono subset_closure
    h.base_window.bounded.isCompact_closure.measure_lt_top.ne)
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with k hk
  have hs : k • closure B ⊆ B := by
    rintro _ ⟨z,hz,rfl⟩
    exact h.contract hk hz
  have he := measureReal_mono (μ := volume) hs h.base_window.bounded.measure_lt_top.ne
  rw [measureReal_def,Measure.addHaar_smul_of_nonneg volume hk.1.le,
    Complex.finrank_real_complex,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)] at he
  exact he

theorem frontier_null : volume (frontier (base s r t η)) = 0 := by
  have hb := h.base_window.bounded.isCompact_closure.measure_lt_top (μ := volume)
  rw [h.base_open.frontier_eq,← measureReal_eq_zero_iff (measure_ne_top_of_subset sdiff_subset hb.ne),
    measureReal_sdiff subset_closure h.base_open.measurableSet hb.ne,h.closure_area,sub_self]

theorem wing_ae (i : Bool) : Band.openWing s r t η i =ᵐ[volume] wing s r t η i := by
  have he : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ frontier (base s r t η) := by
    rw [ae_iff]
    simpa using h.frontier_null
  rw [h.base_open.frontier_eq] at he
  filter_upwards [he] with z hz
  refine ⟨fun h' => openWing_subset i h',fun h' => ?_⟩
  exact ⟨h'.1.1,lt_of_not_ge fun h₀ => hz ⟨h.closure_of_le h₀,h'.2.1⟩,h'.2.2⟩

end Valid

private theorem plane_eq (hb : SiteBound S M) (hN : 0 < N) {U V : Set ℂ} (hu : Window U)
    (hv : Window V) (hs : U ⊆ V) (he : U =ᵐ[volume] V) :
    planeReading S (magnify N U) = planeReading S (magnify N V) := by
  rw [planeReading_eq (hu.magnify hN),planeReading_eq (hv.magnify hN)]
  apply average_eq_of_inclusion_area hb (hu.magnify hN) (hv.magnify hN) (image_mono hs)
  change volume.real (N • U) = volume.real (N • V)
  rw [measureReal_def,measureReal_def,Measure.addHaar_smul_of_nonneg volume hN.le,
    Measure.addHaar_smul_of_nonneg volume hN.le,measure_congr he]

theorem Valid.remove_boundary (h : Valid s r t η) (hb : SiteBound S M) (hN : 0 < N) :
    Curve.reading S N (base s r t η) (wing s r t η true) (wing s r t η false) =
      Curve.reading S N (base s r t η) (Band.openWing s r t η false)
        (Band.openWing s r t η true) := by
  rw [Curve.reading_symm]
  simp only [Curve.reading,conditional,magnify,← image_union]
  have he (i : Bool) := EventuallyEqSet.union (EventuallyEqSet.refl (ae volume) (base s r t η))
    (h.wing_ae i)
  have hs (i : Bool) := union_subset_union (Subset.refl (base s r t η))
    (openWing_subset (s := s) (r := r) (t := t) (η := η) i)
  have h₁ (i : Bool) := plane_eq hb hN (h.base_window.union (h.open_window i))
    (h.base_window.union (Valid.wing_window i)) (hs i) (he i)
  have h₂ := plane_eq hb hN ((h.base_window.union (h.open_window false)).union (h.open_window true))
    ((h.base_window.union (Valid.wing_window false)).union (Valid.wing_window true))
    (union_subset_union (hs false) (openWing_subset true)) ((he false).union (h.wing_ae true))
  simp only [magnify] at h₁ h₂
  rw [h₁ true,h₁ false,h₂]

end UniqueCFT.Geometry.Collar.Band
end
