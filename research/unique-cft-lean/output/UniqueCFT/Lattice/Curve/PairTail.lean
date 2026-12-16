module

public import UniqueCFT.Entropy.Curve.ExteriorPair
public import UniqueCFT.Lattice.Curve.Tail
public import UniqueCFT.Lattice.Curve.Seam
public import UniqueCFT.Lattice.Isolated.Removal
public import UniqueCFT.Entropy.Partition.Sample
import UniqueCFT.Lattice.ContactTransfer.Margin

/-! The full quantum exterior can be recovered by intersecting it
with large balls, uniformly in the lattice mesh. Reversal of an
unbounded opening is also an equality of the original readings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Set Metric Filter MeasureTheory QFTModel.Ising3D
open UniqueCFT.Geometry (planeReading planeReading_eq)
open Entropy.Partition (sampleInfo sampleInfo_average)

variable {H X C D A B K : Set ℂ} {N : ℝ}

theorem exterior_complement (S : Finset Site → ℝ) (hN : 0 < N)
    (hx : Window X) (hb : Window B) (hd : Disjoint X B)
    (hc : Narrow.CurveCover (frontier (X ∪ B))) :
    planeReading S (magnify N (X ∪ (closure (X ∪ B))ᶜ)) = planeReading S (magnify N B) := by
  let A := closure (X ∪ B) \ X
  have ha : Window A :=
    (show Window (closure (X ∪ B)) from
      ⟨isClosed_closure.measurableSet,(hx.union hb).bounded.closure⟩).sdiff hx
  have he : magnify N (X ∪ (closure (X ∪ B))ᶜ) = (magnify N A)ᶜ := by
    ext z
    simp only [ContactTransfer.mem_magnify_iff hN,mem_union,mem_compl_iff,A,Set.mem_sdiff]
    tauto
  have hi : B ⊆ A := fun _ hz =>
    ⟨subset_closure (.inr hz),disjoint_left.mp hd.symm hz⟩
  have hf : Narrow.CurveCover (A \ B) := hc.mono fun _ hz =>
    ⟨hz.1.1,fun h => (interior_subset h).elim hz.1.2 hz.2⟩
  rw [he,Geometry.planeReading_pure,planeReading_eq (ha.magnify hN),
    planeReading_eq (hb.magnify hN)]
  exact integral_congr_ae ((scaled_sites hN hb ha (ae_of_cover hi hf)).mono
    fun _ hw => congrArg S hw.symm)

theorem reading_reverse (S : Finset Site → ℝ) (hN : 0 < N)
    (hx : Window X) (hc : Window C) (hd : Window D)
    (hi : Disjoint X (C ∪ D)) (hj : Disjoint C D)
    (hf : Narrow.CurveCover (frontier (X ∪ C ∪ D))) :
    reading S N X (closure (X ∪ C ∪ D))ᶜ C =
      exteriorPair S N (C ∪ D) X - exteriorPair S N D (X ∪ C) := by
  have he := exterior_complement S hN hx (hc.union hd) hi
    (by rwa [← union_assoc])
  rw [← union_assoc] at he
  have ht := exterior_complement S hN (hx.union hc) hd
    (disjoint_union_left.mpr ⟨hi.mono_right subset_union_right,hj⟩) hf
  have hu (B D : Set ℂ) : magnify N B ∪ magnify N D = magnify N (B ∪ D) :=
    (image_union _ _ _).symm
  rw [reading,Geometry.conditional,exteriorPair_reverse,hu,hu,hu,union_right_comm X _ C,he,ht]

private theorem info_mean (ν : CriticalState) (hN : 0 < N) (hh : Window H) (ha : Window A) :
    Integrable (sampleInfo (planeEntropy ν) (magnify N H) (magnify N A)) law ∧
      (∫ ω, sampleInfo (planeEntropy ν) (magnify N H) (magnify N A) ω ∂law) =
        pairMean (planeEntropy ν) N H A := by
  have hu := hh.magnify hN
  have hv := ha.magnify hN
  rw [pairMean,Geometry.mutualInfo,planeReading_eq hu,planeReading_eq hv,planeReading_eq (hu.union hv)]
  exact sampleInfo_average (planeEntropy_empty ν) hu hv

theorem exteriorPair_approx (ν : CriticalState)
    (hh : Window H) (hx : Window X) (hd : Disjoint H X)
    (hf : Narrow.CurveCover (frontier (X ∪ H))) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ N : ℝ, 1 ≤ N →
      exteriorPair (planeEntropy ν) N H X -
        pairMean (planeEntropy ν) N H (ball 0 L \ closure (X ∪ H)) ∈ Icc 0 ε := by
  let S := planeEntropy ν
  let B := X ∪ H
  have hb := hx.union hh
  filter_upwards [tail_uniform ν hb he] with L hL
  intro N hn
  have hN := zero_lt_one.trans_le hn
  let K : Set ℂ := ball 0 L
  let A := K \ closure B
  have hk : Window K := window_ball _ _
  have ha : Window A := hk.sdiff ⟨isClosed_closure.measurableSet,hb.bounded.closure⟩
  let F (ω) := S (sitesAt N ω H) + S (sitesAt N ω B) - S (sitesAt N ω X)
  let G := sampleInfo S (magnify N H) (magnify N A)
  have hi := integrable_sites S (hh.magnify hN)
  have hj := integrable_sites S (hb.magnify hN)
  have hm := integrable_sites S (hx.magnify hN)
  have hF : Integrable F law := (hi.add hj).sub hm
  have hG := info_mean ν hN hh ha
  have hu : ∀ᵐ ω ∂law, F ω - G ω ∈ Icc 0 ε := by
    filter_upwards [scaled_sites hN (hk.sdiff hb) ha (ae_sdiff K hf)] with ω hw
    have h₁ : sitesAt N ω H ⊆ sitesAt N ω B :=
      sites_mono (hb.magnify hN).bounded (image_mono subset_union_right) ω
    have h₂ : sitesAt N ω B ⊆ sitesAt N ω K :=
      sites_mono (hk.magnify hN).bounded (image_mono hL.1) ω
    have h₃ : sitesAt N ω B \ sitesAt N ω H = sitesAt N ω X := by
      unfold B
      rw [sitesAt_union hN hx hh]
      exact Finset.union_sdiff_cancel_right (sitesAt_disjoint hN hx hh hd.symm ω)
    have h₄ : sitesAt N ω A = sitesAt N ω K \ sitesAt N ω B := by
      refine Eq.trans hw.symm ?_
      rw [show magnify N (K \ B) = magnify N K \ magnify N B from
        image_sdiff (smul_right_injective ℂ hN.ne') _ _]
      exact sites_sdiff (hk.magnify hN).bounded (hb.magnify hN).bounded ω
    change S (sitesAt N ω H) + S (sitesAt N ω B) - S (sitesAt N ω X) -
      cmi S (sitesAt N ω H) ∅ (sitesAt N ω A) ∈ _
    rw [← h₃,h₄]
    constructor
    · apply sub_nonneg.mpr
      simp only [S,cmi,Finset.union_empty,Finset.empty_union,planeEntropy_empty,sub_zero]
      exact regionEntropy_exteriorMonotone (planeLaw ν) _ _ _ _ Finset.Subset.rfl
        h₁ disjoint_sdiff_self_left
    exact sub_le_iff_le_add'.mpr ((UniqueCFT.Isolated.truncate_exterior ν h₁ h₂).trans
      (add_le_add le_rfl (hL.2 N hn ω)))
  have heq : exteriorPair (planeEntropy ν) N H X = ∫ ω, F ω ∂law := by
    rw [exteriorPair,planeReading_eq (hh.magnify hN),planeReading_eq (hb.magnify hN),
      planeReading_eq (hx.magnify hN)]
    exact ((integral_sub (hi.add hj) hm).trans
      (congrArg (fun x => x - average S (magnify N X)) (integral_add hi hj))).symm
  change exteriorPair (planeEntropy ν) N H X - pairMean (planeEntropy ν) N H A ∈ Icc 0 ε
  rw [heq,← hG.2,← integral_sub hF hG.1]
  exact ⟨integral_nonneg_of_ae (hu.mono fun _ h => h.1),
    (integral_mono_ae (hF.sub hG.1) (integrable_const ε) (hu.mono fun _ h => h.2)).trans_eq
      (by rw [integral_const,probReal_univ,one_smul])⟩

end UniqueCFT.Entropy.Sweep.Curve
end
