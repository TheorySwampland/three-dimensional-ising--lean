module

public import UniqueCFT.Entropy.Curve.CommonLimit
public import UniqueCFT.Entropy.Curve.Measured
public import UniqueCFT.Lattice.Curve.MeasuredSite

/-! Finiteness for separated quantum probes with a common measured
record, obtained directly from domination for each conditioning pattern.
No duality of the mixed algebra is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open MeasureTheory Filter ContactTransfer Metric Set
open QFTModel.Ising3D (CriticalState)
open scoped ENNReal

variable {N : ℕ → ℝ} {P A Y : Set ℂ} {a : ℝ≥0∞}

theorem pin_bounded (ν : CriticalState) (hN : Tendsto N atTop atTop)
    (hw : Windows P A Y) (hd : Disjoint (closure A) (closure Y)) :
    ∃ C : ℝ, ∀ᶠ n in atTop, pinReading (Pinned.regionProfile (planeLaw ν)) (N n) P ∅ A Y ≤ C := by
  let M (n : ℕ) := max (N n) 1
  have hm (n : ℕ) : 0 < M n := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨δ,hδ,hs⟩ := sampled_separated hm hw.left_window hw.right_window hd
  obtain ⟨η,C,hη,_,hc⟩ := exists_planeSeparatedBound ν (diam A) hδ
  refine ⟨Real.log C,?_⟩
  filter_upwards [hN.eventually (eventually_ge_atTop 1),hN.inv_tendsto_atTop.eventually_le_const hη]
    with n hn he
  have hmn : M n = N n := max_eq_left hn
  change (N n)⁻¹ ≤ η at he
  rw [← hmn] at he ⊢
  have hbound (ω : Circle × ℂ) :
      pinSample (Pinned.regionProfile (planeLaw ν)) (M n) P ∅ A Y ω ≤ Real.log C := by
    have hpa := sampled_disjoint hm hw.base_window hw.left_window hw.base_left ω n
    have hpy := sampled_disjoint hm hw.base_window hw.right_window hw.base_right ω n
    have hay := sampled_disjoint hm hw.left_window hw.right_window hw.gap ω n
    rw [pinSample,sample,sites_scaled_empty]
    exact hc.info_le (inv_pos.mpr (hm n)) he (hs ω n)
      (Finset.disjoint_union_right.mpr ⟨hpa,hpy⟩) hay
  simpa only [pinReading,integral_const,probReal_univ,one_smul] using
    integral_mono (pinSample_integrable _ (hm n) hw.base_window window_empty
      hw.left_window hw.right_window) (integrable_const _) hbound

theorem pin_finite (ν : CriticalState) (hN : Tendsto N atTop atTop)
    (hw : Windows P A Y) (hd : Disjoint (closure A) (closure Y))
    (hl : LowerCost (fun n => pinReading (Pinned.regionProfile (planeLaw ν)) (N n) P ∅ A Y) a) :
    a ≠ ⊤ := by
  obtain ⟨_,hb⟩ := pin_bounded ν hN hw hd
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hl.bound hb)

end UniqueCFT.Entropy.Sweep.Curve
end
