module

public import UniqueCFT.Lattice.ContactTransfer.Compact
public import UniqueCFT.Entropy.Isolated.Open
public import UniqueCFT.Lattice.Planar.Dual
import UniqueCFT.Lattice.Planar.Curve

/-!
# Inner recovery of the exterior of a compact plane window

A bounded observation in the open exterior eventually lies in the
growing annulus. A second inner approximation recovers all exterior
operators, then patch duality gives the required commutant inclusion.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Isolated

open Entropy Entropy.Sweep PulseWord.Algebra StripWindow Planar ContactTransfer
open Coupling (globalGerm)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter MeasureTheory Metric Set

variable {ν : CriticalState} {p : NormalizationTest} {a N : ℕ → ℝ} {μ : FieldLaw}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    {X U A : Set ℂ} {ω : Circle × ℂ}

/-- Only the probe and the excluded region are fixed in physical coordinates. -/
def innerPair (X U : Set ℂ) (N : ℕ → ℝ) (ω : Circle × ℂ) (n : ℕ) : Pair :=
  pair (magnify (N n) X) (magnify (N n) (ball 0 (n:ℝ) \ U)) ω

include hμ

theorem openLimit : Entropy.Isolated.OpenLimit D.net := by
  intro B _ ho T ht
  apply D.net_le_of_curve (Coupling.locallyGenerated (ν := ν) hμ) Narrow.CurveCover.empty
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz.1
  obtain ⟨d,hd,hs⟩ := Metric.isOpen_iff.mp (ho i) _ hi
  exact ⟨d,hd,(D.isotone hs).trans (ht i)⟩

theorem exterior_le (hu : Bornology.IsBounded U) (ha : IsOpen A)
    (hne : A.Nonempty) (hi : closure U ⊆ A) :
    (D.net A).commutant ≤ D.net (closure U)ᶜ := by
  obtain ⟨i,hw,hc⟩ := Patch.covers_compact ha hne hi hu.isCompact_closure
  have ht := (D.dual (ν := ν) hμ i hc).trans (D.system.stage_le (i := i) hw)
  simpa only [VonNeumannAlgebra.commutant_commutant] using anti ht

theorem recover_exterior (hN : Tendsto N atTop atTop) (ha : ∀ᶠ n in atTop, a n = (N n)⁻¹)
    (hω : ω.2 ∈ cell) (hx : IsOpen X) (hb : Bornology.IsBounded X)
    (hi : X ⊆ U) :
    Recovers (innerPair X U N ω) (vacuum globalGerm μ.toMeasure)
      (D.net X) (D.net (closure U)ᶜ) := by
  let W (k : ℕ) : Set ℂ := ball 0 (k:ℝ) \ closure U
  have ho (k) : IsOpen (W k) := isOpen_ball.sdiff isClosed_closure
  have hm : Monotone W := fun _ _ h =>
    sdiff_subset_sdiff (ball_subset_ball (Nat.cast_le.mpr h)) Subset.rfl
  have he : ⋃ k, W k = (closure U)ᶜ := by
    ext z
    rw [mem_iUnion]
    refine ⟨fun ⟨_,hz⟩ => hz.2,fun hz => ?_⟩
    obtain ⟨k,hk⟩ := exists_nat_gt (dist z 0)
    exact ⟨k,mem_ball.mpr hk,hz⟩
  apply Recovers.of_inner_right ((openLimit D hμ).inner D.isotone hm ho he _)
  intro k
  have hd : Disjoint X (W k) :=
    Set.disjoint_left.mpr fun _ hx hw => hw.2 (subset_closure (hi hx))
  have hw : Bornology.IsBounded (W k) := isBounded_ball.subset sdiff_subset
  apply recovers_of_interior (ν := ν) hμ D _ ω.1 hx (ho k) hb hw hd
  · apply containsInterior (F := fun _ => X) hN ha hω (tendsto_const_nhds (x := (0 : ℝ)))
      (hx.preimage continuous_snd) hb
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
    exact fun _ hz => (mem_sites ((show Window X from ⟨hx.measurableSet,hb⟩).magnify hn).bounded).mpr
      ((mem_magnify_iff hn).mpr hz)
  · apply containsInterior (F := fun _ => W k) hN ha hω (tendsto_const_nhds (x := (0 : ℝ)))
      ((ho k).preimage continuous_snd) hw
    filter_upwards [hN.eventually (eventually_gt_atTop 0),eventually_ge_atTop k] with n hn hkn
    intro i hz
    have ht : Bornology.IsBounded (magnify (N n) (ball 0 (n:ℝ) \ U)) :=
      ((window_ball 0 (n:ℝ)).magnify hn).bounded.subset (image_mono sdiff_subset)
    have hx' := ((show Window X from ⟨hx.measurableSet,hb⟩).magnify hn).bounded
    apply Finset.mem_sdiff.mpr
    rw [mem_sites ht, mem_sites hx', mem_magnify_iff hn, mem_magnify_iff hn]
    exact ⟨⟨(hm hkn hz).1,fun hs => hz.2 (subset_closure hs)⟩,
      fun hs => hz.2 (subset_closure (hi hs))⟩

end UniqueCFT.Isolated
end
