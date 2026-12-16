module

public import UniqueCFT.Entropy.Pulse.Variation.Step
public import UniqueCFT.Entropy.FiniteArm.Extension

/-!
# Finiteness before comparing different placements

A one-sided pressure estimate suffices to transport finite loss along
a change of shape. Padding and the finite contact of straight strips
then cover all pairs of arms. This argument uses neither the rectangle
comparison nor the identification of an intermediate segment algebra.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Wedge PulseWord PulseWord.Algebra FiniteArm
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {Ω : H} {N : Net H} {R h τ k : ℝ}
    {u : Frames N Ω h τ k} {c : DiskSeam u R} {V : RailMotion N Ω R} {s : Speed R h τ k}
    {l p q r l' r' : Path}

def FiniteMoves (d : Rejoins c V s) (D : RailSchedule N Ω R) (v : Vacuum Ω) : Prop :=
  ∀ {l p q r : Path} (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) {j m : Index s p q} (side : Bool),
    j ≤ m → j.val (!side) = m.val (!side) → (placement d he hw D v).expense j m ≠ ⊤

namespace FiniteMoves

variable {d : Rejoins c V s} {D : RailSchedule N Ω R} {v : Vacuum Ω}
    (e : FiniteMoves d D v)
    (hr : (spatialGain Ω).Represents Ω)
    (hg : Gluing N R h τ k) (hd : TubeDuality N s)

include e

theorem comparable (he : Path.endpoint p = Path.endpoint q) (hw : Path.Straight (l++p++r))
    {j m : Index s p q} (h : j ≤ m) :
    (placement d he hw D v).loss j ≠ ⊤ ↔ (placement d he hw D v).loss m ≠ ⊤ := by
  have h₁ := le_middle he h
  have h₂ := middle_le he h
  exact ((placement d he hw D v).finite_iff v h₁ (e he hw true h₁ rfl)).trans
    ((placement d he hw D v).finite_iff v h₂ (e he hw false h₂ rfl))

theorem all (he : Path.endpoint p = Path.endpoint q) (hw : Path.Straight (l++p++r))
    (j m : Index s p q) :
    (placement d he hw D v).loss j ≠ ⊤ ↔ (placement d he hw D v).loss m ≠ ⊤ := by
  obtain ⟨a,hj,hm⟩ := common he j m
  exact (e.comparable he hw hj).symm.trans (e.comparable he hw hm)

include hr hg hd

theorem change (he : Path.endpoint p = Path.endpoint q) (hw : Path.Straight (l++p++r))
    (hl : full N Ω R h τ k l p ≠ ⊤) (ht : full N Ω R h τ k (l++p) r ≠ ⊤) :
    full N Ω R h τ k l q ≠ ⊤ ∧ full N Ω R h τ k (l++q) r ≠ ⊤ := by
  let x := deformation d he hw
  exact (x.last_finite (d := D) (v := v) hr hg hd hw he).mp ((e.all he hw x.first x.last).mp
    ((x.first_finite hr hg hd hw).mpr ⟨hl,ht⟩))

theorem pair_transfer (h₁ : Path.endpoint l = Path.endpoint l')
    (h₂ : Path.endpoint r = Path.endpoint r') (hl : Path.Straight l) (ht : Path.Straight r)
    (hf : full N Ω R h τ k l r ≠ ⊤) : full N Ω R h τ k l' r' ≠ ⊤ := by
  have hu : (spatialGain Ω).cut.Realizes (full N Ω R h τ k) := c.cuts.realizes v
  have hi : full N Ω R h τ k l' r ≠ ⊤ := by
    have hw : Path.Straight ([]++l++r) := hl.append ht
    exact (e.change hr hg hd h₁ hw (by rw [hu.nil_left]; exact ENNReal.zero_ne_top) hf).2
  have hl' : Path.Straight l' := by
    obtain ⟨n,hn⟩ := hl
    exact ⟨n,h₁.symm.trans hn⟩
  have hw : Path.Straight (l'++r++[]) := by simpa only [List.append_nil] using hl'.append ht
  exact (e.change hr hg hd h₂ hw hi (by rw [hu.nil_right]; exact ENNReal.zero_ne_top)).1

theorem full_finite (hc : FiniteContact N Ω R) (p q : Path) :
    full N Ω R h τ k p q ≠ ⊤ := by
  have hu : (spatialGain Ω).cut.Realizes (full N Ω R h τ k) := c.cuts.realizes v
  refine ne_top_of_le_ne_top ?_ (Path.balanced_le hu (v.chain.cut_chain v.symmetric) p q)
  exact e.pair_transfer hr hg hd (Path.balanced_flat p) (Path.balanced_flat q)
    (Path.straight_flats _) (Path.straight_flats _)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hc.flat s.step hu _ _))

theorem loss_finite (hc : FiniteContact N Ω R) (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (j : Index s p q) : (placement d he hw D v).loss j ≠ ⊤ := by
  have hf := e.full_finite hr hg hd hc
  let x := deformation d he hw
  exact (e.all he hw x.first j).mp ((x.first_finite hr hg hd hw).mpr ⟨hf _ _,hf _ _⟩)

end FiniteMoves

end UniqueCFT.Entropy.Pulse.Variation
end
