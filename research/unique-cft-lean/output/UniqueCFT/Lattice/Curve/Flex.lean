module

public import UniqueCFT.Lattice.Curve.FlexMap

/-! Reparametrize a transverse cut while keeping both wings, the
central region and every local group fixed. Only the retained subsets
and the buffer around the cut have to be checked at the new levels. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.LineCut

open Set Narrow Metric

def flex (p : LineCut) {a b : ℝ} (h : p.Bend a b) : LineCut :=
  {p with x := fun z => h.map (p.x z),lip := fun z w =>
    (h.lip (p.x z) (p.x w)).trans (p.lip z w)}

variable {p : LineCut} {a b : ℝ} (h : p.Bend a b)

theorem flex_coord (i : Bool) (z : ℂ) : (p.flex h).coord i z = h.map (p.coord i z) := by
  cases i
  · rfl
  exact (h.neg (p.x z)).symm

theorem flex_wing (i : Bool) : (p.flex h).wing i = p.wing i := by
  ext z
  change (_ ∧ _ ∧ 0 < (p.flex h).coord i z) ↔ (_ ∧ _ ∧ 0 < p.coord i z)
  rw [flex_coord,← h.zero,h.strict.lt_iff_lt,h.zero]
  rfl

theorem flex_keep (i : Bool) :
    (p.flex h).keep i = {z ∈ p.wing i | p.coord i z ≤ b} := by
  ext z
  change (_ ∧ (p.flex h).coord i z ≤ 3*p.ρ/2) ↔ _
  rw [flex_wing,flex_coord,← h.map_b,h.strict.le_iff_le]
  rfl

theorem flex_cut (i : Bool) :
    (p.flex h).cut i = {z ∈ p.wing i | a ≤ p.coord i z ∧ p.coord i z ≤ b} := by
  ext z
  change (z ∈ (p.flex h).keep i ∧ 5*p.ρ/4 ≤ (p.flex h).coord i z) ↔ _
  rw [flex_keep,flex_coord,← h.map_a,h.strict.le_iff_le]
  exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩

theorem flex_unionWing : (p.flex h).unionWing = p.unionWing := by
  rw [unionWing,flex_wing,flex_wing]
  rfl

namespace Bend

theorem level (hx : ∀ c : ℝ, CurveCover {z | p.x z = c ∧ ‖z‖ ≤ p.R}) :
    ∀ c : ℝ, CurveCover {z | (p.flex h).x z = c ∧ ‖z‖ ≤ p.R} := by
  intro c
  by_cases hc : ∃ x, h.map x = c
  · obtain ⟨x,rfl⟩ := hc
    exact (hx x).mono fun _ hz => ⟨h.strict.injective hz.1,hz.2⟩
  exact CurveCover.empty.mono fun z hz => (hc ⟨p.x z,hz.1⟩).elim

theorem valid
    (hb : ∀ z ∈ p.support, ‖z‖ + 2*p.δ ≤ p.R)
    (hin : ∀ z ∈ p.U, 0 < p.x z)
    (hout : ∀ z ∈ p.V, p.x z < 0)
    (hl : Disjoint p.U p.B) (hr : Disjoint p.V p.B)
    (hh : p.hole ⊆ p.B)
    (hd : p.gate.separated p.hole (p.U ∪ p.B)ᶜ)
    (hm : p.joint ⊆ p.B \ p.hole)
    (hn : ∀ z ∈ p.joint, |p.x z| ≤ p.ρ)
    (hx : ∀ z ∈ p.B \ p.hole, p.x z = 0 → z ∈ p.joint ∪ p.seam)
    (hk : ∀ i, (p.flex h).keep i ⊆ p.ends i ∪ p.seam)
    (hf : ∀ i, thickening (2*p.δ) ((p.flex h).cut i) ⊆ p.ends i ∪ p.seam)
    (he : Disjoint (p.ends false) (p.ends true))
    (hg : ∀ k < p.count, p.gate.separated (p.gate.group k) (p.gate.before k)) :
    (p.flex h).Valid := by
  refine ⟨hb,?_,?_,hl,hr,hh,hd,hm,?_,?_,hk,hf,he,hg⟩
  · exact fun z hz => h.zero.symm.trans_lt (h.strict (hin z hz))
  · exact fun z hz => (h.strict (hout z hz)).trans_eq h.zero
  · intro z hz
    have hs := h.lip (p.x z) 0
    rw [h.zero,sub_zero,sub_zero] at hs
    exact hs.trans (hn z hz)
  exact fun z hz he => hx z hz (h.strict.injective (he.trans h.zero.symm))

end Bend

theorem Valid.flex (h₀ : p.Valid) (h : p.Bend a b)
    (hr : ∀ i, (p.flex h).keep i ⊆ p.ends i ∪ p.seam)
    (hb : ∀ i, thickening (2*p.δ) ((p.flex h).cut i) ⊆ p.ends i ∪ p.seam) :
    (p.flex h).Valid :=
  h.valid h₀.bound h₀.inlet h₀.outlet h₀.left h₀.right h₀.hole h₀.deep h₀.middle
    h₀.narrow h₀.axis hr hb h₀.ends h₀.groups

end UniqueCFT.Entropy.Sweep.Curve.LineCut
end
