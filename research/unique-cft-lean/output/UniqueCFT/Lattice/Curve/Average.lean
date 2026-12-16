module

public import UniqueCFT.Lattice.Curve.Pair
public import UniqueCFT.Lattice.Curve.Uniform
public import UniqueCFT.Entropy.Curve.Pair

/-! Both variational comparisons after averaging over the true random
orientation and cell displacement. The box threshold of each trial
may depend on the frame. Only the product bound is uniform. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ContactTransfer

open Entropy Entropy.Sweep Entropy.Sweep.Curve Partition PulseWord.Algebra StripWindow Planar
open Coupling (globalGerm)
open UniqueCFT.Geometry (planeReading_eq)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter MeasureTheory Set

variable {ν : CriticalState} {p : NormalizationTest} {a N : ℕ → ℝ} {μ : FieldLaw}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hN : Tendsto N atTop atTop) (ha : ∀ᶠ n in atTop, a n = (N n)⁻¹)
    {U V : Set ℂ}

theorem curved_mean (ν : CriticalState) (hu : Window U) (hv : Window V) (hd : Disjoint U V)
    {n : ℕ} (hn : 0 < N n) :
    Integrable (fun ω => (curvedPair N U V ω n).cost ν) law ∧
      (∫ ω, (curvedPair N U V ω n).cost ν ∂law) = pairMean (planeEntropy ν) (N n) U V := by
  have hu' := hu.magnify hn
  have hv' := hv.magnify hn
  simp only [curvedPair,pair_eq ν hu' hv' (scaled_disjoint hn hd),pairMean,
    Geometry.mutualInfo,planeReading_eq hu',planeReading_eq hv',planeReading_eq (hu'.union hv')]
  exact sampleInfo_average (planeEntropy_empty ν) hu' hv'

include hμ hN ha in
theorem curved_pairs (hp : ∀ n, 0 < N n) :
    PairTransfer (planeEntropy ν) N (vacuum globalGerm μ.toMeasure) D.net := by
  constructor
  · exact fun _ _ => curved_finite D hμ hN ha
  · intro U V hu hu' hv hv' hd x hx
    have hm (n) := curved_mean ν ⟨hu.measurableSet,hu'⟩ ⟨hv.measurableSet,hv'⟩
      (hd.mono subset_closure subset_closure) (hp n)
    have ht := StripWindow.average_lower (fun n => (hm n).1)
      (.of_forall fun n => ae_of_all _ fun ω => (curvedPair N U V ω n).cost_nonneg ν)
      (fun _ hz => curved_lower D hμ hN ha hu hu' hv hv' hd hz) hx
    exact ht.mono fun n hn => hn.trans_eq (hm n).2
  intro U V X Y hu hv hx hx' hy hy' hi hj hd x he
  have hd' := (hd.mono subset_closure subset_closure).mono hi hj
  have hm (n) := curved_mean ν hu hv (hd'.mono subset_closure subset_closure) (hp n)
  obtain ⟨C,hc⟩ := pair_uniform ν hu hv hd' hN
  have ht := StripWindow.average_upper (M := C) (fun n => (hm n).1)
    (hc.mono fun _ hn => ae_of_all _ hn)
    (fun _ hz => curved_upper D hμ hN ha hu hv hx hx' hy hy' hi hj hd hz) he
  exact ht.mono fun n hn => (hm n).2.symm.trans_lt hn

end UniqueCFT.ContactTransfer
end
