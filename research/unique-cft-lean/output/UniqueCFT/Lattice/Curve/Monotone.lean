module

public import UniqueCFT.Lattice.Curve.Probe
public import UniqueCFT.Entropy.Curve.ProbeMean

/-! All elementary inclusion increments in the actual averaged
lattice state are nonnegative and increase with the free probe. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Set
open QFTModel.Ising3D (CriticalState)

variable (ν : CriticalState) {P B T V : Set ℂ}

theorem extend_mono (hp : Window P) (hb : Window B) (ht : Window T) (hv : Window V)
    (hd : Disjoint T V) :
    ProbeMonotone (Pinned.regionProfile (planeLaw ν)) P B P (B ∪ T) V := by
  apply ProbeMonotone.of_site _ hp hb hp (hb.union ht) hv
  intro N hN ω A ha
  rw [sampleIncrement,sitesAt_union hN hb ht]
  exact plane_extend_probe ν _ _ ha (sitesAt_disjoint hN ht hv hd ω)

theorem record_mono (hp : Window P) (hb : Window B) (ht : Window T) (hv : Window V)
    (hd : Disjoint P T) (he : Disjoint (P ∪ T) (B ∪ V)) :
    ProbeMonotone (Pinned.regionProfile (planeLaw ν)) P B (P ∪ T) B V := by
  apply ProbeMonotone.of_site _ hp hb (hp.union ht) hb hv
  intro N hN ω A ha
  have hi := sitesAt_disjoint hN (hp.union ht) (hb.union hv) he ω
  rw [sitesAt_union hN hp ht,sitesAt_union hN hb hv] at hi
  rw [sampleIncrement,sitesAt_union hN hp ht]
  exact plane_record_probe ν (sitesAt_disjoint hN hp ht hd ω) hi ha

theorem promote_mono (hp : Window P) (hb : Window B) (ht : Window T) (hv : Window V)
    (hd : Disjoint P T) (he : Disjoint (P ∪ T) (B ∪ V)) :
    ProbeMonotone (Pinned.regionProfile (planeLaw ν)) (P ∪ T) B P (B ∪ T) V := by
  apply ProbeMonotone.of_site _ (hp.union ht) hb hp (hb.union ht) hv
  intro N hN ω A ha
  have hi := sitesAt_disjoint hN (hp.union ht) (hb.union hv) he ω
  rw [sitesAt_union hN hp ht,sitesAt_union hN hb hv] at hi
  rw [sampleIncrement,sitesAt_union hN hp ht,sitesAt_union hN hb ht]
  exact plane_promote_probe ν (sitesAt_disjoint hN hp ht hd ω) hi ha

end UniqueCFT.Entropy.Sweep.Curve
end
