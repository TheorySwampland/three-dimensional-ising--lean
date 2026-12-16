module

public import UniqueCFT.Model.Loop.MeasuredUpper
public import UniqueCFT.Model.Loop.MixedLower

/-! Exterior comparison for a free probe and a measured region.
Only the second region needs mixed duality. The probe may be
enlarged by an arbitrarily small open margin. -/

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

theorem mixed_upper (hp : IsOpen P) (hp' : Bornology.IsBounded P)
    (_hc : Narrow.CurveCover (frontier P)) (hb : IsOpen B) (hb' : Bornology.IsBounded B)
    (hd : Narrow.CurveCover (frontier B)) (hi : Disjoint P B)
    (he : GNS.mixed hμ hR B P = (GNS.mixed hμ hR (closure (B ∪ P))ᶜ P).commutant) :
    Curve.MixedUpper (Pinned.regionProfile (planeLaw ν)) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) P B := by
  intro X Y hx hy hy' hX hY x hx'
  have hpos := (mutual_nonneg (GNS.vacuum_information R).unit _ _).trans_lt hx'
  have hm (n : ℕ) := Curve.mixedPair_measured (planeLaw ν) (exp_pos (t n)) hx
    ⟨hb.measurableSet,hb'⟩ ⟨hp.measurableSet,hp'⟩
  simp_rw [Function.comp_apply,hm]
  rcases X.eq_empty_or_nonempty with h₀ | hn
  · subst X
    exact .of_forall fun n => (ContactTransfer.measuredMean_empty _ _ _ _).1.trans_lt hpos
  rcases (B ∪ P).eq_empty_or_nonempty with h₀ | hn'
  · have hB : B = ∅ := eq_empty_of_forall_notMem fun z hz =>
      (show z ∉ B ∪ P by rw [h₀]; simp) (.inl hz)
    have hP : P = ∅ := eq_empty_of_forall_notMem fun z hz =>
      (show z ∉ B ∪ P by rw [h₀]; simp) (.inr hz)
    rw [hB,hP]
    exact .of_forall fun n => (ContactTransfer.measuredMean_empty _ _ _ _).2.trans_lt hpos
  rw [union_comm P B] at hY
  obtain ⟨Z,V,hZ,_,hz,hsep,hV,hv,hf,hcost⟩ :=
    GNS.mixed_outside hμ hR hy hy' (hb'.union hp') hY he x hx'
  obtain ⟨u,hu,hu'⟩ := Planar.Patch.covers_compact hy (hn.mono (subset_closure.trans hX))
    hX hx.bounded.isCompact_closure
  obtain ⟨v,hb₀,hp₀,hw,ht⟩ :=
    Planar.Patch.mixed_cover hb hd hi.symm hZ (hn'.mono (subset_closure.trans hz)) hz (hb'.union hp')
  have hv' : Disjoint v.window V :=
    disjoint_left.mpr fun _ h₁ h₂ => hv h₂ (subset_closure (ht (subset_closure h₁)))
  exact h.stage_upper hx window_empty ⟨hb.measurableSet,hb'⟩ ⟨hp.measurableSet,hp'⟩
    (disjoint_empty _) hi.symm u v (subset_closure.trans hu') hb₀
    (by rw [union_empty]; exact hu'.trans u.inside) hw
    (hsep.mono (hu.trans subset_closure) (ht.trans subset_closure))
    (GNS.measured_patch_net hμ hR u hy (subset_closure.trans hu))
    (GNS.measured_patch_dual hμ hR v hV hp₀ hv') hf hcost

theorem mixed_upper_exact (hp : IsOpen P) (hp' : Bornology.IsBounded P)
    (hc : Narrow.CurveCover (frontier P)) (hb : IsOpen B) (hb' : Bornology.IsBounded B)
    (hd : Narrow.CurveCover (frontier B)) (hi : Disjoint P B)
    (he : Curve.MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) B P) :
    Curve.MixedUpper (Pinned.regionProfile (planeLaw ν)) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) P B :=
  h.mixed_upper hp hp' hc hb hb' hd hi (GNS.measured_exact hμ hR hb hp hd hc hi.symm he)

end UniqueCFT.FixedArmLimit
end
