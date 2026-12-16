module

public import UniqueCFT.Entropy.Inner.Far.Cut
public import UniqueCFT.Entropy.Inner.Rectangle.Clip

/-! Express the weak monotonicity difference using a conditional
information against the exterior. This identity is only applied
within a finite volume, before passage to the infinite lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open Finset Polygon.Rectangle

variable {ι : Type*} [DecidableEq ι] {T : Finset ι} {S : Finset ι → ℝ}

theorem complement_cmi {A B D : Finset ι} (hp : PureOn S T)
    (ha : A ⊆ T) (hb : B ⊆ T) (hd : D ⊆ T)
    (hab : Disjoint A B) (had : Disjoint A D) (hbd : Disjoint B D) :
    cmi S A B (T \ (A ∪ B ∪ D)) = S (A ∪ B) + S (A ∪ D) - S B - S D := by
  let Q := T \ (A ∪ B ∪ D)
  have hu : A ∪ B ∪ Q ∪ D = T := by
    rw [union_right_comm, union_sdiff_of_subset (union_subset (union_subset ha hb) hd)]
  have hq : Disjoint Q (A ∪ B ∪ D) := sdiff_disjoint
  have hc := disjoint_union_right.mp hq
  have h₁ : S (B ∪ Q) = S (A ∪ D) :=
    hp _ _ (disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨hab.symm,hbd⟩,disjoint_union_right.mpr
        ⟨(disjoint_union_right.mp hc.1).1,hc.2⟩⟩) (by rw [← hu]; ac_rfl)
  have h₂ : S (A ∪ B ∪ Q) = S D :=
    hp _ _ (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨had,hbd⟩,hc.2⟩) hu
  change cmi S A B Q = _
  rw [cmi,h₁,h₂]

theorem clip_complement_cmi (hp : PureOn S T) (p : ι → ℂ) {A B D : Set ℂ}
    (hab : Disjoint A B) (had : Disjoint A D) (hbd : Disjoint B D) :
    cmi S (clip T p A) (clip T p B) (clip T p (A ∪ B ∪ D)ᶜ) =
      S (clip T p (A ∪ B)) + S (clip T p (A ∪ D)) - S (clip T p B) - S (clip T p D) := by
  simp only [clip_compl,clip_union]
  exact complement_cmi hp (sub _ _ _) (sub _ _ _) (sub _ _ _)
    (disjoint T p hab) (disjoint T p had) (disjoint T p hbd)

namespace Column

def sideCost (S : Finset Site → ℝ) (g : Column) (r : ℝ) :=
  average S (g.U r ∪ g.B r) + average S (g.U r ∪ (g.D r ∪ g.V r)) -
    average S (g.B r) - average S (g.D r ∪ g.V r)

def finiteSide (g : Column) (r : ℝ) (T : Finset ι) (p : ι → ℂ) (S : Finset ι → ℝ) :=
  S (clip T p (g.U r ∪ g.B r)) + S (clip T p (g.U r ∪ (g.D r ∪ g.V r))) -
    S (clip T p (g.B r)) - S (clip T p (g.D r ∪ g.V r))

theorem Valid.finiteSide_eq {g : Column} (h : g.Valid) {r : ℝ} (hr : g.N ≤ r)
    (hp : PureOn S T) (p : ι → ℂ) :
    g.finiteSide r T p S = cmi S (clip T p (g.U r)) (clip T p (g.B r))
      (clip T p (g.outside r)) :=
  (clip_complement_cmi (A := g.U r) (B := g.B r) hp p (Set.disjoint_left.mpr fun _ hz hw => hz.1.2 hw.1.2)
    (h.U_apart hr) (h.B_apart r)).symm

end Column
end UniqueCFT.Entropy.Sweep.Inner.Far
end
