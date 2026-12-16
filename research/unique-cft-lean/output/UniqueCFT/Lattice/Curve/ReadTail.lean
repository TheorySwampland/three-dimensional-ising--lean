module

public import UniqueCFT.Entropy.Curve.Exterior
public import UniqueCFT.Entropy.Curve.ReadTail
public import UniqueCFT.Lattice.Curve.Seam
public import UniqueCFT.Lattice.Curve.Tail
public import UniqueCFT.Lattice.PlanePinConvergence
import UniqueCFT.Lattice.ContactTransfer.Margin

/-! Uniform recovery of the unbounded exterior read by bounded open
truncations. The entropy of the unbounded region never occurs. The
tail bound is independent of the magnification and of the number of
spin outcomes at the prior record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Set Metric MeasureTheory Filter QFTModel.Ising3D

theorem read_tail (ν : CriticalState) {P T X K : Finset PlaneSite}
    (hp : Disjoint P (T ∪ X)) (ht : Disjoint T X) (hb : P ∪ T ∪ X ⊆ K) :
    let S := Pinned.regionProfile (planeLaw ν)
    S P (X ∪ T) - S (P ∪ T) X -
      (S P (K \ (P ∪ T ∪ X)) - S (P ∪ T) (K \ (P ∪ T ∪ X))) ∈
      Icc 0 (planeEntropy ν (P ∪ T ∪ X) + planeEntropy ν K -
        planeEntropy ν (K \ (P ∪ T ∪ X))) := by
  let B := P ∪ T ∪ X
  have h := tendsto_planeProfile ν
  have hi := ((h P (X ∪ T)).sub (h (P ∪ T) X)).sub
    ((h P (K \ B)).sub (h (P ∪ T) (K \ B)))
  have ho := ((h ∅ B).add (h ∅ K)).sub (h ∅ (K \ B))
  have he : Pinned.regionProfile (planeLaw ν) ∅ = planeEntropy ν :=
    funext (Pinned.regionProfile_unpinned _)
  rw [he] at ho
  have hf := tendsto_planeBox.eventually (eventually_ge_atTop K)
  constructor
  · exact ge_of_tendsto hi (hf.mono fun n hn =>
      ((Pinned.law (planeBoxLaw n) _).read_tail hp ht hb hn).1)
  exact le_of_tendsto_of_tendsto hi ho (hf.mono fun n hn =>
    ((Pinned.law (planeBoxLaw n) _).read_tail hp ht hb hn).2)

variable {P T X K B : Set ℂ} {N : ℝ}

private theorem sites_diff (hN : 0 < N) (hk : Window K) (hb : Window B)
    (ω : Circle × ℂ) :
    sitesAt N ω (K \ B) = sitesAt N ω K \ sitesAt N ω B := by
  ext i
  simp only [sitesAt,Finset.mem_sdiff,mem_sites ((hk.sdiff hb).magnify hN).bounded,
    mem_sites (hk.magnify hN).bounded,mem_sites (hb.magnify hN).bounded,
    ContactTransfer.mem_magnify_iff hN,Set.mem_sdiff]

theorem exteriorRead_approx (ν : CriticalState) (hp : Window P) (hx : Window X) (ht : Window T)
    (hd : Disjoint P (T ∪ X)) (hg : Disjoint T X)
    (hf : Narrow.CurveCover (frontier (P ∪ T ∪ X))) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ N : ℝ, 1 ≤ N →
      exteriorRead (Pinned.regionProfile (planeLaw ν)) N P X T -
        readReading (Pinned.regionProfile (planeLaw ν)) N P
          (ball 0 L \ closure (P ∪ T ∪ X)) T ∈ Icc 0 ε := by
  let S := Pinned.regionProfile (planeLaw ν)
  let B := P ∪ T ∪ X
  have hb := (hp.union ht).union hx
  filter_upwards [tail_uniform ν hb he] with L hL
  intro N hn
  have hN := zero_lt_one.trans_le hn
  let K : Set ℂ := ball 0 L
  let A := K \ closure B
  have hk : Window K := window_ball _ _
  have ha : Window A := hk.sdiff ⟨isClosed_closure.measurableSet,hb.bounded.closure⟩
  let E := pinValue S N P (X ∪ T) - pinValue S N (P ∪ T) X - readSample S N P A T
  have hi := pinValue_integrable S hN hp (hx.union ht)
  have hj := pinValue_integrable S hN (hp.union ht) hx
  have hm := readSample_integrable S hN hp ha ht
  have hE : Integrable E law := (hi.sub hj).sub hm
  have hu : ∀ᵐ ω ∂law, E ω ∈ Icc 0 ε := by
    filter_upwards [scaled_sites hN (hk.sdiff hb) ha (ae_sdiff K hf)] with ω hw
    have h₁ := sitesAt_disjoint hN hp (ht.union hx) hd ω
    rw [sitesAt_union hN ht hx] at h₁
    have h₂ := sitesAt_disjoint hN ht hx hg ω
    have h₃ : sitesAt N ω B ⊆ sitesAt N ω K :=
      sites_mono (hk.magnify hN).bounded (image_mono hL.1) ω
    have h₄ : sitesAt N ω A = sitesAt N ω K \ sitesAt N ω B :=
      Eq.trans hw.symm (sites_diff hN hk hb ω)
    have h₅ := hL.2 N hn ω
    change planeEntropy ν (sitesAt N ω B) + planeEntropy ν (sitesAt N ω K) -
      planeEntropy ν (sitesAt N ω K \ sitesAt N ω B) ≤ ε at h₅
    have h₆ : sitesAt N ω B = sitesAt N ω P ∪ sitesAt N ω T ∪ sitesAt N ω X := by
      unfold B
      rw [sitesAt_union hN (hp.union ht) hx,sitesAt_union hN hp ht]
    rw [h₆] at h₃ h₄ h₅
    have h := read_tail ν h₁ h₂ h₃
    change S (sitesAt N ω P) (sitesAt N ω (X ∪ T)) -
      S (sitesAt N ω (P ∪ T)) (sitesAt N ω X) -
      (S (sitesAt N ω P) (sitesAt N ω A) - S (sitesAt N ω (P ∪ T)) (sitesAt N ω A)) ∈ _
    rw [sitesAt_union hN hx ht,sitesAt_union hN hp ht,h₄]
    exact ⟨h.1,h.2.trans h₅⟩
  have heq : exteriorRead S N P X T - readReading S N P A T = ∫ ω, E ω ∂law := by
    unfold E
    rw [integral_sub' (hi.sub hj) hm,integral_sub' hi hj]
    rfl
  change exteriorRead S N P X T - readReading S N P A T ∈ Icc 0 ε
  rw [heq]
  exact ⟨integral_nonneg_of_ae (hu.mono fun _ h => h.1),
    (integral_mono_ae hE (integrable_const ε) (hu.mono fun _ h => h.2)).trans_eq
      (by rw [integral_const,probReal_univ,one_smul])⟩

end UniqueCFT.Entropy.Sweep.Curve
end
