module

public import UniqueCFT.Lattice.Curve.Null
public import UniqueCFT.Entropy.Curve.Reading
public import UniqueCFT.Entropy.SweepUnfold
import UniqueCFT.Lattice.ContactTransfer.Margin
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A finite-length seam changes none of the sampled regions outside
a null set of placements, including after a physical rescaling. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open MeasureTheory Set Filter Bornology

variable {A B U V B' U' V' : Set ℂ} {N : ℝ}

theorem ae_of_cover (h : A ⊆ B) (hc : Narrow.CurveCover (B \ A)) : A =ᵐ[volume] B :=
  ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr h, measure_empty],hc.volume_zero⟩

theorem ae_split (hu : U ⊆ A) (hc : Narrow.CurveCover (frontier U)) :
    U ∪ (A \ closure U) =ᵐ[volume] A := by
  apply ae_of_cover (union_subset hu sdiff_subset)
  apply hc.mono
  exact fun _ hx => ⟨by_contra fun h => hx.2 (.inr ⟨hx.1,h⟩),
    fun h => hx.2 (.inl (interior_subset h))⟩

theorem ae_sdiff (A : Set ℂ) (hc : Narrow.CurveCover (frontier B)) :
    A \ B =ᵐ[volume] A \ closure B := by
  symm
  apply ae_of_cover (sdiff_subset_sdiff_right subset_closure)
  apply hc.mono
  exact fun _ hx => ⟨by_contra fun h => hx.2 ⟨hx.1.1,h⟩,
    fun h => hx.1.2 (interior_subset h)⟩

theorem scaled_sites (hN : 0 < N) (ha : Window A) (hb : Window B) (he : A =ᵐ[volume] B) :
    (fun ω => sites ω (magnify N A)) =ᵐ[law] (fun ω => sites ω (magnify N B)) := by
  apply sites_ae_eq (ha.magnify hN) (hb.magnify hN)
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure ℂ)
    (inv_ne_zero hN.ne')).ae he] with z hz
  exact ((ContactTransfer.mem_magnify_iff hN).trans
    (hz.trans (ContactTransfer.mem_magnify_iff hN).symm))

theorem reading_congr (S : Finset Site → ℝ) (hN : 0 < N)
    (hb : Window B) (hu : Window U) (hv : Window V)
    (hb' : Window B') (hu' : Window U') (hv' : Window V')
    (heb : B =ᵐ[volume] B') (heu : U =ᵐ[volume] U') (hev : V =ᵐ[volume] V') :
    reading S N B U V = reading S N B' U' V' := by
  rw [← (sample_eq S hN hb hu hv).2, ← (sample_eq S hN hb' hu' hv').2]
  apply integral_congr_ae
  filter_upwards [scaled_sites hN hb hb' heb, scaled_sites hN hu hu' heu,
    scaled_sites hN hv hv' hev] with ω h₀ h₁ h₂
  unfold sample
  rw [h₀,h₁,h₂]

theorem reading_cut (S : Finset Site → ℝ) (hN : 0 < N) (ha : IsOpen A) (hb : IsOpen B)
    (hba : IsBounded A) (hbb : IsBounded B) (hca : Narrow.CurveCover (frontier A))
    (hcb : Narrow.CurveCover (frontier B)) :
    reading S N (A ∩ B) (A \ B) (B \ A) =
      reading S N (A ∩ B) (A \ closure B) (B \ closure A) := by
  have wa : Window A := ⟨ha.measurableSet,hba⟩
  have wb : Window B := ⟨hb.measurableSet,hbb⟩
  exact reading_congr S hN (wa.inter wb) (wa.sdiff wb) (wb.sdiff wa) (wa.inter wb)
    (wa.sdiff ⟨isClosed_closure.measurableSet,hbb.closure⟩)
    (wb.sdiff ⟨isClosed_closure.measurableSet,hba.closure⟩)
    .rfl (ae_sdiff A hcb) (ae_sdiff B hca)

end UniqueCFT.Entropy.Sweep.Curve
end
