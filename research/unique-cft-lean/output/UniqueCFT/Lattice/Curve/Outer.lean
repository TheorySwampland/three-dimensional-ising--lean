module

public import UniqueCFT.Lattice.Curve.RegionGroup
public import UniqueCFT.Entropy.TypeI.Localized
public import UniqueCFT.Entropy.TypeI.Annulus

/-! Outer regularity with an additional separated open window.
Localizing each contraction leaves the other window unchanged. Thus
a finite separated union can be handled one component at a time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open PulseWord.Algebra UniqueCFT.Geometry.Wedge Set Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A B : Set ℂ}

structure OuterRegular (M : Set ℂ → VonNeumannAlgebra H) (A : Set ℂ) : Prop where
  opened : IsOpen A
  bounded : Bornology.IsBounded A
  inhabited : A.Nonempty
  remove : ∀ {B : Set ℂ} {T : VonNeumannAlgebra H}, IsOpen B → Bornology.IsBounded B →
    Disjoint (closure A) (closure B) →
    (∀ W : Set ℂ, IsOpen W → closure A ⊆ W → T ≤ M (W ∪ B)) → T ≤ M (A ∪ B)

theorem OuterRegular.of_motion {κ : Type*} {l : Filter κ} [l.NeBot] {u : κ → Motion H}
    (ha : IsOpen A) (hb : Bornology.IsBounded A) (hn : A.Nonempty)
    (hm : PlanarLocal M) (hc : CircleCover M 1) (hs : TypeI.LocalSplit M)
    (hu : ToIdentity u l)
    (h : ∀ᶠ t in l, ∃ V : Set ℂ, IsOpen V ∧ closure A ⊆ V ∧ conjugate (u t) (M V) ≤ M A) :
    OuterRegular M A := by
  refine ⟨ha,hb,hn,?_⟩
  intro B T ho hb' hd ht
  have hi : TypeI.Inside A (closure B)ᶜ :=
    ⟨ha,hb.isCompact_closure,fun _ hx => disjoint_left.mp hd hx⟩
  obtain ⟨D,had,hdc⟩ := hi.intermediate isClosed_closure.isOpen_compl
  obtain ⟨P,hap,hpd⟩ := had.intermediate hdc.isOpen
  obtain ⟨s⟩ := hs hdc.isOpen hpd
  have hdb : Disjoint D B :=
    disjoint_left.mpr fun _ hx hy => hdc.sub (subset_closure hx) (subset_closure hy)
  rw [join_union hm hc ha ho hb hb']
  apply s.localized hu (hm.isotone hap.subset) (hm.locality hdb)
  filter_upwards [h] with t h₁
  obtain ⟨V,hv,hav,hv'⟩ := h₁
  have hpv := hpd.isOpen.inter hv
  refine ⟨M (P ∩ V),hm.isotone inter_subset_left,
    (conjugate_mono _ (hm.isotone inter_subset_right)).trans hv',?_⟩
  rw [← join_union hm hc hpv ho
    (hpd.compact.isBounded.subset (inter_subset_left.trans subset_closure)) hb']
  exact ht _ hpv (subset_inter hap.sub hav)

theorem OuterRegular.union (h : OuterRegular M A) (k : OuterRegular M B)
    (hm : Monotone M) (hd : Disjoint (closure A) (closure B)) :
    OuterRegular M (A ∪ B) := by
  refine ⟨h.opened.union k.opened,h.bounded.union k.bounded,
    h.inhabited.mono subset_union_left,?_⟩
  intro D T ho hb hs ht
  rw [closure_union] at hs
  obtain ⟨ha,hb'⟩ := disjoint_union_left.mp hs
  rw [union_assoc]
  refine h.remove (k.opened.union ho) (k.bounded.union hb)
    (by rw [closure_union]; exact disjoint_union_right.mpr ⟨hd,ha⟩) ?_
  intro U hu hi
  have hv : TypeI.Inside A (U ∩ (closure B)ᶜ) :=
    ⟨h.opened,h.bounded.isCompact_closure,subset_inter hi (fun _ hx => disjoint_left.mp hd hx)⟩
  obtain ⟨V,hav,hvu⟩ := hv.intermediate (hu.inter isClosed_closure.isOpen_compl)
  have hBV : Disjoint (closure B) (closure V) :=
    disjoint_left.mpr fun _ hx hy => (hvu.sub hy).2 hx
  have ht' : T ≤ M (B ∪ (V ∪ D)) := by
    refine k.remove (hvu.isOpen.union ho)
      ((hvu.compact.isBounded.subset subset_closure).union hb)
      (by rw [closure_union]; exact disjoint_union_right.mpr ⟨hBV,hb'⟩) ?_
    intro W hw hbw
    rw [union_left_comm,← union_assoc]
    apply ht _ (hvu.isOpen.union hw)
    rw [closure_union]
    exact union_subset_union hav.sub hbw
  rw [union_left_comm] at ht'
  exact ht'.trans (hm (union_subset_union (hvu.subset.trans inter_subset_left) Subset.rfl))

theorem OuterRegular.of_fill (h : OuterRegular M B)
    (hm : PlanarLocal M) (hc : CircleCover M 1)
    (ha : IsOpen A) (hi : A ⊆ B) (hs : Narrow.CurveCover (B \ A)) (he : M B = M A) :
    OuterRegular M A := by
  have hg : closure B ⊆ closure A :=
    (show closure B ⊆ closure (B \ (B \ A)) from closure_without_seam h.opened hs).trans
      (closure_mono fun _ hz => by_contra fun h' => hz.2 ⟨hz.1,h'⟩)
  have hn : A.Nonempty := by
    by_contra! hu
    rw [hu,closure_empty] at hg
    exact not_nonempty_empty ((h.inhabited.mono subset_closure).mono hg)
  refine ⟨ha,h.bounded.subset hi,hn,?_⟩
  intro D T ho hb hd ht
  rw [join_union hm hc ha ho (h.bounded.subset hi) hb,← he,
    ← join_union hm hc h.opened ho h.bounded hb]
  exact h.remove ho hb (hd.mono_left hg) fun W hw hi' =>
    ht W hw ((closure_mono hi).trans hi')

end UniqueCFT.Entropy.Sweep.Curve
end
