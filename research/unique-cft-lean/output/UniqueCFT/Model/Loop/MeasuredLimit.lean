module

public import UniqueCFT.Model.Loop.MeasuredCollar
public import UniqueCFT.Model.Loop.MeasuredUpper
public import UniqueCFT.Model.Loop.MixedLower

/-! Two mixed endpoints with exact duality. Enlarge the second one,
record its collar and then enlarge the first one. Both measurements
are now realized on the same pair of separated lattice patches. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Planar Entropy.Sweep Entropy.Pulse GNS.Spectrum PulseWord.Algebra
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Set Filter Real

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {A L B P X Y : Set ℂ}
    (h : FixedArmLimit hμ hR α t)

include h

open scoped Topology

theorem measured_upper
    (hoA : IsOpen A) (ha : Bornology.IsBounded A) (hoL : IsOpen L) (hl : Bornology.IsBounded L)
    (hoB : IsOpen B) (hb : Bornology.IsBounded B) (hoY : IsOpen Y) (hy : Bornology.IsBounded Y)
    (hcA : Narrow.CurveCover (frontier A)) (hcL : Narrow.CurveCover (frontier L))
    (hcB : Narrow.CurveCover (frontier B)) (hcY : Narrow.CurveCover (frontier Y))
    (h₁ : Disjoint A L) (h₂ : Disjoint B Y)
    (hd : Disjoint (closure (A ∪ L)) (closure (B ∪ Y)))
    (heA : Curve.MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) A L)
    (heB : Curve.MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) B Y) :
    ∀ x > mutualInfo (GNS.vacuum R) (GNS.mixed hμ hR A L) (GNS.mixed hμ hR B Y),
      ∀ᶠ n in atTop, Curve.measuredMean (planeLaw ν) (exp (t n)) A L B Y < x := by
  intro x hx
  have hΩ := (GNS.vacuum_information R).unit
  have hpos := (mutual_nonneg hΩ _ _).trans_lt hx
  rcases (A ∪ L).eq_empty_or_nonempty with h₀ | hn
  · have hA : A = ∅ := eq_empty_of_forall_notMem fun z hz =>
      (show z ∉ A ∪ L by rw [h₀]; simp) (.inl hz)
    have hL : L = ∅ := eq_empty_of_forall_notMem fun z hz =>
      (show z ∉ A ∪ L by rw [h₀]; simp) (.inr hz)
    rw [hA,hL]
    exact .of_forall fun _ => (ContactTransfer.measuredMean_empty _ _ _ _).1.trans_lt hpos
  rcases (B ∪ Y).eq_empty_or_nonempty with h₀ | hn'
  · have hB : B = ∅ := eq_empty_of_forall_notMem fun z hz =>
      (show z ∉ B ∪ Y by rw [h₀]; simp) (.inl hz)
    have hY : Y = ∅ := eq_empty_of_forall_notMem fun z hz =>
      (show z ∉ B ∪ Y by rw [h₀]; simp) (.inr hz)
    rw [hB,hY]
    exact .of_forall fun _ => (ContactTransfer.measuredMean_empty _ _ _ _).2.trans_lt hpos
  have he := GNS.measured_exact hμ hR hoA hoL hcA hcL h₁ heA
  have he' := GNS.measured_exact hμ hR hoB hoY hcB hcY h₂ heB
  obtain ⟨v,hv,hy',hs,_,hv'⟩ := GNS.measured_enlarge hμ hR hoA hoL (ha.union hl)
    hcL h₁ hoB (hb.union hy) hcB h₂ hn' hd he' hx
  have hs' : Disjoint (closure (A ∪ L)) (closure (v.core ∪ (v.window \ closure v.core))) := by
    rw [GNS.measured_closure]
    exact hs
  have hap := GNS.measured_apart hμ hR hoA v.open_core (hs'.mono subset_closure subset_closure)
  rw [mutual_swap hΩ hap] at hv'
  have hp := PlanePartition.patch v
  have hbound := v.bounded.subset (union_subset v.inside
    (sdiff_subset : v.window \ closure v.core ⊆ v.window))
  obtain ⟨u,hu,hw,ht,hf,hcost⟩ := GNS.measured_enlarge hμ hR v.open_core hp.center hbound
    hp.center_curve hp.left_center hoA (ha.union hl) hcA h₁ hn hs'.symm he hv'
  rw [GNS.measured_closure] at ht
  have hsep : Disjoint (v.core ∪ (v.window \ closure v.core))
      (u.core ∪ (u.window \ closure u.core)) :=
    ht.mono ((union_subset v.inside sdiff_subset).trans subset_closure)
      ((union_subset u.inside sdiff_subset).trans subset_closure)
  have hq := GNS.measured_apart hμ hR v.open_core u.open_core hsep
  rw [mutual_swap hΩ hq] at hcost
  exact h.stage_upper ⟨hoA.measurableSet,ha⟩ ⟨hoL.measurableSet,hl⟩
    ⟨hoB.measurableSet,hb⟩ ⟨hoY.measurableSet,hy⟩ h₁ h₂ u v hu hv hw hy' ht.symm
    (GNS.measured_patch_collar hμ hR u) (GNS.measured_patch_collar hμ hR v)
    (hf.swap hΩ hq) hcost

theorem measured_limit
    (hoA : IsOpen A) (ha : Bornology.IsBounded A) (hoL : IsOpen L) (hl : Bornology.IsBounded L)
    (hoB : IsOpen B) (hb : Bornology.IsBounded B) (hoY : IsOpen Y) (hy : Bornology.IsBounded Y)
    (hcL : Narrow.CurveCover (frontier L)) (hcY : Narrow.CurveCover (frontier Y))
    (h₁ : Disjoint A L) (h₂ : Disjoint B Y)
    (hd : Disjoint (closure (A ∪ L)) (closure (B ∪ Y)))
    (hcA : Narrow.CurveCover (frontier A)) (hcB : Narrow.CurveCover (frontier B))
    (heA : Curve.MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) A L)
    (heB : Curve.MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) B Y) :
    Tendsto (fun n => Curve.measuredMean (planeLaw ν) (exp (t n)) A L B Y) atTop
      (𝓝 (mutualInfo (GNS.vacuum R) (GNS.mixed hμ hR A L) (GNS.mixed hμ hR B Y))) :=
  tendsto_order.mpr
    ⟨(h.measured_lower hoA ha hoL hl hoB hb hoY hy hcL hcY h₁ h₂ hd).2,
      h.measured_upper hoA ha hoL hl hoB hb hoY hy hcA hcL hcB hcY h₁ h₂ hd heA heB⟩

end UniqueCFT.FixedArmLimit
end
