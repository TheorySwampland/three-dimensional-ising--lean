module

public import UniqueCFT.Model.Loop.StateMark
public import UniqueCFT.Lattice.Curve.Protect

/-! The simultaneous exceptional set for a family of windows dilated
about a fixed arbitrary center. Each time slice may contain seams.
The marking is only required to be nested in the moving frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Pulse Entropy.Sweep Entropy.Sweep.Curve Entropy.Planar
open Geometry.Wedge Spectrum Set Metric Narrow Bornology
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {ξ : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p ξ μ)
    (hR : IsWightmanReconstruction μ R) {A K : ℝ → Set ℂ} {f : ℝ → ℝ} {l r Δ : ℝ}
    {U P C : Set ℂ}

theorem mixedExact_from_translate (hs : IsScaleCovariant μ Δ) (c : ℂ) (ho : IsOpen U)
    (he : MixedExact (planeNet (completedGround hμ hR).net) (diagonal hμ hR)
      (Homeomorph.addRight c ⁻¹' U) (Homeomorph.addRight c ⁻¹' P)) :
    MixedExact (planeNet (completedGround hμ hR).net) (diagonal hμ hR) U P := by
  obtain ⟨u,_,hm⟩ := mixed_similarity hμ hR hs 1 (-c) (show (0:ℝ) < 1 from zero_lt_one)
  simp only [rotation_apply,Circle.coe_one,one_mul,one_smul,sub_neg_eq_add] at hm
  have hu (B : Set ℂ) (hb : IsOpen B) :
      mixed hμ hR (Homeomorph.addRight c ⁻¹' B) (Homeomorph.addRight c ⁻¹' P) =
        conjugate u (mixed hμ hR B P) := by
    change mixed hμ hR ((fun z => z+c) ⁻¹' B) ((fun z => z+c) ⁻¹' P) = _
    rw [mixed,mixed,(hm B).1 hb,(hm P).2,PulseWord.Algebra.conjugate_join]
  unfold MixedExact at he
  rw [← preimage_union,← (Homeomorph.addRight c).preimage_closure,← preimage_compl] at he
  change (mixed hμ hR _ _).commutant ≤ mixed hμ hR _ _ at he
  rw [hu _ isClosed_closure.isOpen_compl,hu _ ho,conjugate_commutant] at he
  change (mixed hμ hR (closure (U ∪ P))ᶜ P).commutant ≤ mixed hμ hR U P
  simpa only [conjugate_inv] using conjugate_mono u⁻¹ he

theorem countable_marked_center (hs : IsScaleCovariant μ Δ) (c : ℂ) (hlr : l < r)
    (hf : ∀ t ∈ Icc l r, 0 < f t)
    (ho : ∀ t ∈ Icc l r, IsOpen (A t))
    (hb : ∀ t ∈ Icc l r, IsBounded (A t))
    (hc : ∀ t ∈ Icc l r, CurveCover (frontier (A t)))
    (hm : ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, s < t →
      ∀ z ∈ closure (A s), (f s / f t) • (z-c)+c ∈ interior (closure (A t)))
    (hk : ∀ t ∈ Icc l r, IsOpen (K t))
    (hk' : ∀ t ∈ Icc l r, CurveCover (frontier (K t)))
    (hk'' : ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, s < t →
      ∀ z ∈ K s, (f s / f t) • (z-c)+c ∈ K t) :
    {s ∈ Ioo l r | ¬ MixedExact (planeNet (completedGround hμ hR).net)
      (diagonal hμ hR) (A s) (K s \ closure (A s))}.Countable := by
  let T := Homeomorph.addRight c
  let Y (s) := interior (closure (A s))
  let B (s) := T ⁻¹' Y s
  let W (s) := T ⁻¹' K s
  have hi : Isometry T.symm := by
    apply Isometry.of_dist_eq
    intro z w
    exact dist_sub_right z w c
  have hy (s) (hs' : s ∈ Icc l r) : IsBounded (B s) := by
    unfold B
    rw [← T.image_symm]
    exact hi.lipschitzWith.isBounded_image ((hb s hs').closure.subset interior_subset)
  have ht (s) (hs' : s ∈ Icc l r) (t) (ht' : t ∈ Icc l r) (hst : s < t) :
      ∀ z ∈ closure (B s), (f s / f t) • z ∈ B t := by
    intro z hz
    have hz' : z+c ∈ closure (A s) :=
      closure_minimal interior_subset isClosed_closure
        (T.continuous.closure_preimage_subset _ hz)
    have h := hm s hs' t ht' hst _ hz'
    rwa [add_sub_cancel_right] at h
  have hw (s) (hs' : s ∈ Icc l r) (t) (ht' : t ∈ Icc l r) (hst : s < t) :
      ∀ z ∈ W s, (f s / f t) • z ∈ W t := by
    intro z hz
    have h := hk'' s hs' t ht' hst (z+c) hz
    rwa [add_sub_cancel_right] at h
  have hj := countable_marked hμ hR hs hlr hf (fun _ _ => isOpen_interior.preimage T.continuous)
    hy (fun _ h => Patch.cover_preimage hi.lipschitzWith
      ((hc _ h).mono (frontier_interior_subset.trans frontier_closure_subset))) ht
    (fun _ h => (hk _ h).preimage T.continuous)
    (fun _ h => Patch.cover_preimage hi.lipschitzWith (hk' _ h)) hw
  apply hj.mono
  rintro x ⟨hx,hn⟩
  refine ⟨hx,fun he => hn ?_⟩
  have hx' := Ioo_subset_Icc_self hx
  apply mark_filled hμ hR ⟨ho _ hx',hb _ hx',hc _ hx'⟩
  apply mixedExact_from_translate hμ hR hs c isOpen_interior
  rwa [preimage_sdiff,(Homeomorph.addRight c).preimage_closure]

theorem countable_marked_center_fixed (hs : IsScaleCovariant μ Δ) (c : ℂ) (hlr : l < r)
    (hf : ∀ t ∈ Icc l r, 0 < f t)
    (ho : ∀ t ∈ Icc l r, IsOpen (A t))
    (hb : ∀ t ∈ Icc l r, IsBounded (A t))
    (hc : ∀ t ∈ Icc l r, CurveCover (frontier (A t)))
    (hm : ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, s < t →
      ∀ z ∈ closure (A s), (f s / f t) • (z-c)+c ∈ interior (closure (A t)))
    (hC : Region C) :
    {s ∈ Ioo l r | ¬ MixedExact (planeNet (completedGround hμ hR).net)
      (diagonal hμ hR) (A s) ((fun z => f s • (z-c)+c) ⁻¹' C \ closure (A s))}.Countable := by
  apply countable_marked_center hμ hR hs c hlr hf ho hb hc hm
  · exact fun _ _ => hC.isOpen.preimage (by fun_prop)
  · intro s hs'
    obtain ⟨K,hK⟩ := MixedInset.lipschitz c (hf s hs')
    have he : (fun z => f s • (z-c)+c) = ⇑(MixedInset.homeo c (hf s hs')) := by
      funext z
      change f s • (z-c) + c = f s • z - (f s-1) • c
      rw [smul_sub,sub_smul,one_smul,sub_sub_eq_add_sub,sub_add_eq_add_sub]
    rw [he]
    exact Patch.cover_preimage hK hC.curve
  intro s _ t ht _ z hz
  change f t • ((f s / f t) • (z-c)+c-c)+c ∈ C
  rw [add_sub_cancel_right,smul_smul,mul_div_cancel₀ _ (hf t ht).ne']
  exact hz

end UniqueCFT.GNS
end
