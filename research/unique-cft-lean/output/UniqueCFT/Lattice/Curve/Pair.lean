module

public import UniqueCFT.Entropy.Curve.Reading
public import UniqueCFT.Lattice.Curve.Bound
public import UniqueCFT.Lattice.Isolated.Upper

/-! Inner recovery and outer localization of two arbitrary bounded
open windows. Separation of closures is needed only for finiteness
and the upper estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ContactTransfer

open Entropy Entropy.Sweep PulseWord.Algebra StripWindow Planar
open Coupling (globalGerm)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter MeasureTheory Set

def curvedPair (N : ℕ → ℝ) (U V : Set ℂ) (ω : Circle × ℂ) (n : ℕ) :=
  pair (magnify (N n) U) (magnify (N n) V) ω

variable {ν : CriticalState} {p : NormalizationTest} {a N : ℕ → ℝ} {μ : FieldLaw}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hN : Tendsto N atTop atTop) (ha : ∀ᶠ n in atTop, a n = (N n)⁻¹)
    {U V X Y : Set ℂ} {ω : Circle × ℂ}

include hμ hN ha

theorem curved_recovers (hω : ω.2 ∈ cell) (ho : IsOpen U) (hu : Bornology.IsBounded U)
    (he : IsOpen V) (hv : Bornology.IsBounded V) (hd : Disjoint U V) :
    Recovers (curvedPair N U V ω) (vacuum globalGerm μ.toMeasure) (D.net U) (D.net V) := by
  have hw : Window U := ⟨ho.measurableSet,hu⟩
  have hw' : Window V := ⟨he.measurableSet,hv⟩
  apply recovers_of_interior (ν := ν) hμ D _ ω.1 ho he hu hv hd
  · apply containsInterior (F := fun _ => U) hN ha hω (tendsto_const_nhds (x := (0 : ℝ)))
      (ho.preimage continuous_snd) hu
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
    exact fun _ hz => (mem_sites (hw.magnify hn).bounded).mpr ((mem_magnify_iff hn).mpr hz)
  · apply containsInterior (F := fun _ => V) hN ha hω (tendsto_const_nhds (x := (0 : ℝ)))
      (he.preimage continuous_snd) hv
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
    intro i hi
    apply Finset.mem_sdiff.mpr
    rw [mem_sites (hw'.magnify hn).bounded,mem_sites (hw.magnify hn).bounded,
      mem_magnify_iff hn,mem_magnify_iff hn]
    exact ⟨hi,fun h => Set.disjoint_left.mp hd h hi⟩

theorem curved_finite (ho : IsOpen U) (hu : Bornology.IsBounded U)
    (he : IsOpen V) (hv : Bornology.IsBounded V) (hd : Disjoint (closure U) (closure V)) :
    FiniteInfo (vacuum globalGerm μ.toMeasure) (D.net U) (D.net V) := by
  obtain ⟨_,hc⟩ := controlled_pair ν ⟨ho.measurableSet,hu⟩ ⟨he.measurableSet,hv⟩ hd hN
  obtain ⟨ω,hω⟩ := ae_mem_cell.exists
  exact (curved_recovers D hμ hN ha hω ho hu he hv (hd.mono subset_closure subset_closure)).integrable
    (norm_vacuum _ _) (hc ω)

theorem curved_lower (ho : IsOpen U) (hu : Bornology.IsBounded U)
    (he : IsOpen V) (hv : Bornology.IsBounded V) (hd : Disjoint (closure U) (closure V))
    {x : ℝ} (hx : x < mutualInfo (vacuum globalGerm μ.toMeasure) (D.net U) (D.net V)) :
    ∀ᵐ ω ∂law, ∀ᶠ n in atTop, x < (curvedPair N U V ω n).cost ν := by
  obtain ⟨_,hc⟩ := controlled_pair ν ⟨ho.measurableSet,hu⟩ ⟨he.measurableSet,hv⟩ hd hN
  filter_upwards [ae_mem_cell] with ω hω
  exact StripWindow.lower ν (norm_vacuum _ _) (hc ω)
    (curved_recovers D hμ hN ha hω ho hu he hv (hd.mono subset_closure subset_closure)) hx

theorem curved_upper (hu : Window U) (hv : Window V)
    (hx : IsOpen X) (hx' : Bornology.IsBounded X) (hy : IsOpen Y) (hy' : Bornology.IsBounded Y)
    (hi : closure U ⊆ X) (hj : closure V ⊆ Y) (hd : Disjoint (closure X) (closure Y))
    {x : ℝ} (he : mutualInfo (vacuum globalGerm μ.toMeasure) (D.net X) (D.net Y) < x) :
    ∀ᵐ ω ∂law, ∀ᶠ n in atTop, (curvedPair N U V ω n).cost ν < x := by
  have hxy := hd.mono subset_closure subset_closure
  obtain ⟨_,hc⟩ := controlled_pair ν hu hv (hxy.mono hi hj) hN
  filter_upwards [ae_mem_cell] with ω hω
  exact upper_of_integrable ν (norm_vacuum _ _) (hc ω)
    (UniqueCFT.Isolated.locates D hμ hN ha hu hv hx hx' hy hy' hi hj hxy hω)
    (curved_finite D hμ hN ha hx hx' hy hy' hd) he

end UniqueCFT.ContactTransfer
end
