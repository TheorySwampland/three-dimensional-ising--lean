module

public import UniqueCFT.Entropy.Loop.TorqueTip
public import UniqueCFT.Entropy.Loop.TorqueInside
public import UniqueCFT.Entropy.Half.Order

/-! An active panel with an internal separator. The separator is cut
in the conditioning region. Both ordinary information estimates can
have two angular tips. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Panel

open Set Half MeasureTheory Filter TwoSided

def Separated (K L : ℝ) (A B : Set ℂ) : Prop :=
  ∃ T : Finset ℂ, T.card ≤ 2 ∧ ∀ z ∈ A, ∃ t ∈ T, ‖z-t‖ ≤ K*L ∧
    ∀ w ∈ B, ‖z-t‖ ≤ K*‖z-w‖

structure Frame (K L : ℝ) (A V E : Set ℂ) : Prop where
  active : Window A
  region : Window V
  outer : Window E
  nested : A ⊆ V
  thick : V ⊆ E
  slit : ∃ P H : Set ℂ, A ⊆ P ∧ P ⊆ V ∧ H ⊆ V ∧ Disjoint P H ∧
    Separated K L P (V \ (P ∪ H) ∪ Eᶜ) ∧ Separated K L H Vᶜ

variable {K L e d : ℝ} {A V E : Set ℂ} {F : Finset ℂ} {ω : Circle × ℂ} {U : Finset Site}

theorem Separated.finite_info {P Q : Set ℂ} (hs : Separated K L P Q)
    (ν : ProbabilityMeasure (Site → Bool)) (hF : MeshAt K F)
    (hk : 1 ≤ K) (he : 0 ≤ e) (hd : 1 ≤ d) (hL : 0 < L)
    (hb : DiskBudget U (Pinned.profile ν U) (position ω) e d)
    {R T : Finset Site} (hR : R ⊆ U) (hT : T ⊆ U) (ha : Disjoint R T)
    (hp : ∀ i ∈ R, position ω i ∈ P) (hq : ∀ i ∈ T, position ω i ∈ Q) :
    cmi (Pinned.profile ν U ∅) R ∅ T ≤ tipCost F (K*d) e * (1+Real.log (2+L)) := by
  obtain ⟨J,hJ,h⟩ := hs
  have ht : TippedAt K L (position ω) R T J := by
    intro i hi
    obtain ⟨t,ht,hu,hv⟩ := h _ (hp i hi)
    exact ⟨t,ht,hu,fun j hj => hv _ (hq j hj)⟩
  exact (Pinned.info_unpinned ν hR hT).trans_le
    (ht.information hJ ν hF hk he hd hL hR hT ha hb)

theorem Frame.finite_gain (g : Frame K L A V E) (ν : ProbabilityMeasure (Site → Bool))
    (hF : MeshAt K F) (hk : 1 ≤ K) (he : 0 ≤ e) (hd : 1 ≤ d) (hL : 0 < L)
    (hb : DiskBudget U (Pinned.profile ν U) (position ω) e d)
    (hE : sites ω E ⊆ U) :
    gain (finiteEntropy ν U) (sites ω A) (sites ω V) (sites ω E) ≤
      2 * tipCost F (K*d) e * (1+Real.log (2+L)) := by
  obtain ⟨P,H,ha,hp,hh,hdis,h₁,h₂⟩ := g.slit
  have hP := g.region.bounded.subset hp
  have hH := g.region.bounded.subset hh
  have h₃ := sites_mono hP ha ω
  have h₄ := sites_mono g.region.bounded hp ω
  have h₅ := sites_mono g.region.bounded hh ω
  have h₆ := sites_mono g.outer.bounded g.thick ω
  have h₇ : Disjoint (sites ω P) (sites ω H) := Finset.disjoint_left.mpr
    fun _ hi hj => Set.disjoint_left.mp hdis ((mem_sites hP).mp hi) ((mem_sites hH).mp hj)
  let Q := sites ω V \ (sites ω P ∪ sites ω H) ∪ (U \ sites ω E)
  have hV := h₆.trans hE
  have hQ : Q ⊆ U := Finset.union_subset (Finset.sdiff_subset.trans hV) Finset.sdiff_subset
  have hPQ : Disjoint (sites ω P) Q := Finset.disjoint_union_right.mpr
    ⟨disjoint_sdiff_self_right.mono_left Finset.subset_union_left,
      disjoint_sdiff_self_right.mono_left (h₄.trans h₆)⟩
  have hq (i) (hi : i ∈ Q) : position ω i ∈ (V \ (P ∪ H) ∪ Eᶜ) := by
    unfold Q at hi
    simpa only [Finset.mem_union,Finset.mem_sdiff,mem_sites g.region.bounded,mem_sites hP,
      mem_sites hH,mem_sites g.outer.bounded,mem_union,Set.mem_sdiff,mem_compl_iff]
      using (Finset.mem_union.mp hi).imp_right
        (fun h => (Finset.mem_sdiff.mp h).2)
  have hu := h₁.finite_info ν hF hk he hd hL hb (h₄.trans hV) hQ hPQ
    (fun _ hi => (mem_sites hP).mp hi) hq
  have hv := h₂.finite_info ν hF hk he hd hL hb (h₅.trans hV)
    (show U \ sites ω V ⊆ U from Finset.sdiff_subset)
    (disjoint_sdiff_self_right.mono_left h₅)
    (fun _ hi => (mem_sites hH).mp hi)
    (fun _ hi hw => (Finset.mem_sdiff.mp hi).2 ((mem_sites g.region.bounded).mpr hw))
  have hl := Pinned.law ν U
  have hpur : PureOn (Pinned.profile ν U ∅) U := by
    simpa only [Finset.sdiff_empty] using hl.pure ∅ (Finset.empty_subset _)
  have hc := excision (hl.submodular ∅ (Finset.empty_subset _)) hpur h₃ h₄ h₅ h₆ hE h₇
  have hg : gain (Pinned.profile ν U ∅) (sites ω A) (sites ω V) (sites ω E) =
      gain (finiteEntropy ν U) (sites ω A) (sites ω V) (sites ω E) := by
    rw [gain,Pinned.profile_unpinned ν hV,Pinned.profile_unpinned ν
      (Finset.sdiff_subset.trans hV),Pinned.profile_unpinned ν (Finset.sdiff_subset.trans hE),
      Pinned.profile_unpinned ν (Finset.sdiff_subset.trans hE)]
    rfl
  rw [←hg,mul_assoc,two_mul]
  exact hc.trans (add_le_add hu hv)

def price (S : Finset Site → ℝ) (A V E : Set ℂ) :=
  average S V - average S (V \ A) +
    (average S (E \ (V \ A)) - average S (E \ V))

def Budget (S : Finset Site → ℝ) (K D : ℝ) : Prop :=
  ∀ L, 0 < L → ∀ A V E, Frame K L A V E → price S A V E ≤ D * (1+Real.log (2+L))

theorem Frame.mean {S : Finset Site → ℝ} {C : ℝ} (g : Frame K L A V E)
    (h : ∀ ω, gain S (sites ω A) (sites ω V) (sites ω E) ≤ C) :
    price S A V E ≤ C := by
  have ha := g.region.sdiff g.active
  have hb := g.outer.sdiff ha
  have hc := g.outer.sdiff g.region
  have hv := integrable_sites S g.region
  have hi := integrable_sites S ha
  have hj := integrable_sites S hb
  have hk := integrable_sites S hc
  rw [price,average,average,average,average,←integral_sub hv hi,←integral_sub hj hk]
  erw [←integral_add (hv.sub hi) (hj.sub hk)]
  refine (integral_mono ((hv.sub hi).add (hj.sub hk)) (integrable_const C)
    (fun ω => ?_)).trans_eq (by simp)
  simpa only [gain,Pi.sub_apply,Pi.add_apply,sites_sdiff g.outer.bounded ha.bounded,
    sites_sdiff g.region.bounded g.active.bounded,sites_sdiff g.outer.bounded g.region.bounded]
    using h ω

end UniqueCFT.Entropy.Sweep.Panel
end
