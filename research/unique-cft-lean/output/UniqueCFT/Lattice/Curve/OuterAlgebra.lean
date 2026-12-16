module

public import UniqueCFT.Lattice.Curve.Outer

/-! Outer approximation while a separated subalgebra is held fixed.
The subalgebra may be a classical record in the distant window.
It is kept throughout both steps of the separated-union argument. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open PulseWord.Algebra UniqueCFT.Geometry.Wedge Set Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A B : Set ℂ}

structure OuterAlgebra (M : Set ℂ → VonNeumannAlgebra H) (A : Set ℂ) : Prop where
  opened : IsOpen A
  bounded : Bornology.IsBounded A
  inhabited : A.Nonempty
  remove : ∀ {B : Set ℂ} {D T : VonNeumannAlgebra H}, D ≤ M B →
    Disjoint (closure A) (closure B) →
    (∀ W : Set ℂ, IsOpen W → Bornology.IsBounded W → closure A ⊆ W → T ≤ join (M W) D) →
      T ≤ join (M A) D

namespace OuterAlgebra

theorem of_motion {κ : Type*} {l : Filter κ} [l.NeBot] {u : κ → Motion H}
    (ha : IsOpen A) (hb : Bornology.IsBounded A) (hn : A.Nonempty)
    (hm : PlanarLocal M) (hs : TypeI.LocalSplit M)
    (hu : ToIdentity u l)
    (h : ∀ᶠ t in l, ∃ V : Set ℂ, IsOpen V ∧ closure A ⊆ V ∧ conjugate (u t) (M V) ≤ M A) :
    OuterAlgebra M A := by
  refine ⟨ha,hb,hn,?_⟩
  intro B D T hD hd ht
  have hi : TypeI.Inside A (closure B)ᶜ :=
    ⟨ha,hb.isCompact_closure,fun _ hx => disjoint_left.mp hd hx⟩
  obtain ⟨Q,haq,hqc⟩ := hi.intermediate isClosed_closure.isOpen_compl
  obtain ⟨P,hap,hpq⟩ := haq.intermediate hqc.isOpen
  obtain ⟨s⟩ := hs hqc.isOpen hpq
  have hdb : Disjoint Q B :=
    disjoint_left.mpr fun _ hx hy => hqc.sub (subset_closure hx) (subset_closure hy)
  apply s.localized hu (hm.isotone hap.subset) ((hm.locality hdb).mono le_rfl hD)
  filter_upwards [h] with t h₁
  obtain ⟨V,hv,hav,hv'⟩ := h₁
  exact ⟨M (P ∩ V),hm.isotone inter_subset_left,
    (conjugate_mono _ (hm.isotone inter_subset_right)).trans hv',
    ht _ (hpq.isOpen.inter hv)
      (hpq.compact.isBounded.subset (inter_subset_left.trans subset_closure))
      (subset_inter hap.sub hav)⟩

theorem regular (h : OuterAlgebra M A) (hm : PlanarLocal M) (hc : CircleCover M 1) :
    OuterRegular M A := by
  refine ⟨h.opened,h.bounded,h.inhabited,?_⟩
  intro B T ho hb hd ht
  rw [join_union hm hc h.opened ho h.bounded hb]
  apply h.remove le_rfl hd
  intro W hw hW hi
  rw [← join_union hm hc hw ho hW hb]
  exact ht _ hw hi

theorem union (h : OuterAlgebra M A) (k : OuterAlgebra M B)
    (hm : PlanarLocal M) (hc : CircleCover M 1)
    (hd : Disjoint (closure A) (closure B)) : OuterAlgebra M (A ∪ B) := by
  refine ⟨h.opened.union k.opened,h.bounded.union k.bounded,
    h.inhabited.mono subset_union_left,?_⟩
  intro E D T hD hs ht
  rw [closure_union] at hs
  obtain ⟨ha,hb⟩ := disjoint_union_left.mp hs
  rw [join_union hm hc h.opened k.opened h.bounded k.bounded,join_assoc]
  have hd' : Disjoint (closure A) (closure (B ∪ E)) := by
    rw [closure_union]
    exact disjoint_union_right.mpr ⟨hd,ha⟩
  refine h.remove (PulseWord.Algebra.join_le.mpr
    ⟨hm.isotone subset_union_left,hD.trans (hm.isotone subset_union_right)⟩) hd' ?_
  intro W hw _ hi
  have hv : TypeI.Inside A (W ∩ (closure B)ᶜ) :=
    ⟨h.opened,h.bounded.isCompact_closure,subset_inter hi (fun _ hx => disjoint_left.mp hd hx)⟩
  obtain ⟨V,hav,hvw⟩ := hv.intermediate (hw.inter isClosed_closure.isOpen_compl)
  have hBV : Disjoint (closure B) (closure (V ∪ E)) := by
    rw [closure_union]
    exact disjoint_union_right.mpr ⟨disjoint_left.mpr fun _ hx hy => (hvw.sub hy).2 hx,hb⟩
  have hV := hvw.compact.isBounded.subset subset_closure
  have ht' : T ≤ join (M B) (join (M V) D) := by
    refine k.remove (PulseWord.Algebra.join_le.mpr
      ⟨hm.isotone subset_union_left,hD.trans (hm.isotone subset_union_right)⟩) hBV ?_
    intro Q hQ hQ' hbq
    rw [← join_assoc,join_comm (M Q),← join_union hm hc hvw.isOpen hQ hV hQ']
    apply ht _ (hvw.isOpen.union hQ) (hV.union hQ')
    rw [closure_union]
    exact union_subset_union hav.sub hbq
  rw [← join_assoc,join_comm (M B),join_assoc] at ht'
  exact ht'.trans (join_mono (hm.isotone (hvw.subset.trans inter_subset_left)) le_rfl)

theorem of_fill (h : OuterAlgebra M B) (ha : IsOpen A)
    (hi : A ⊆ B) (hs : Narrow.CurveCover (B \ A)) (he : M B = M A) :
    OuterAlgebra M A := by
  have hg : closure B ⊆ closure A :=
    (show closure B ⊆ closure (B \ (B \ A)) from closure_without_seam h.opened hs).trans
      (closure_mono fun _ hz => by_contra fun h' => hz.2 ⟨hz.1,h'⟩)
  have hn : A.Nonempty := by
    by_contra! hu
    rw [hu,closure_empty] at hg
    exact not_nonempty_empty ((h.inhabited.mono subset_closure).mono hg)
  refine ⟨ha,h.bounded.subset hi,hn,?_⟩
  intro E D T hD hd ht
  rw [← he]
  exact h.remove hD (hd.mono_left hg) fun W hw hW hi' =>
    ht W hw hW ((closure_mono hi).trans hi')

end OuterAlgebra
end UniqueCFT.Entropy.Sweep.Curve
end
