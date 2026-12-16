module

public import UniqueCFT.Entropy.Pulse.Variation.Step
public import UniqueCFT.Geometry.Pulse.LayerNarrow
import Mathlib.Tactic.Linarith

/-! Small openings centred at a changed point. Recentering doubles
the width and consumes a fixed part of the available flat margin.
The height at the centre is then bounded by the original panel data. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Layer PulseWord PulseWord.Algebra Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {Ω : H} {N : Net H} {R h τ k : ℝ}
    {u : Frames N Ω h τ k} {c : DiskSeam u R} {V : RailMotion N Ω R} {s : Speed R h τ k}
    {p q : Path}

def NarrowOpenings (d : Rejoins c V s) (D : RailSchedule N Ω R) (v : Vacuum Ω) : Prop :=
  ∀ {l p q r l' r' : Path} (he : Path.endpoint p = Path.endpoint q)
    (hw : Path.Straight (l++p++r)) (hw' : Path.Straight (l'++p++r'))
    (j : Index s p q) (i : Bool) (a b t : ℝ), a ≤ b →
    Icc a b ⊆ Ioo 0 (offset R h τ k p i) →
    ∃ δ P : ℝ, 0 < δ ∧ 4 ≤ P ∧ ∀ β : ℝ, 0 < β → β ≤ δ → ∀ m n : Index s p q,
      Inside j i a b t m → Inside j i a b t n →
      Single (offset R h τ k p i) β (m.val i) (n.val i) →
      ∀ x₀ c w : ℝ, x₀ ∈ Icc a b → t ≤ c → c ≤ j.val i x₀ → 0 < w → w ≤ δ →
      (∀ x, |x-x₀| ≤ P*w → x ∈ Ioo 0 (offset R h τ k p i) ∧ m.val i x = c) →
      (∀ x, n.val i x ≠ m.val i x → |x-x₀| ≤ w/64) →
      Matched (placement d he hw D v) (placement d he hw' D v) (m,m) (n,n)

theorem recenter {j m n : Index s p q} {i : Bool} {a b t L β δ P : ℝ}
    (hm : Inside j i a b t m) (hn : Inside j i a b t n) (hP : 4 ≤ P)
    (hs : Narrow L β (δ/2) (2*P+1) (m.val i) (n.val i)) :
    ∃ x₀ c w : ℝ, x₀ ∈ Icc a b ∧ t ≤ c ∧ c ≤ j.val i x₀ ∧ 0 < w ∧ w ≤ δ ∧
      (∀ x, |x-x₀| ≤ P*w → x ∈ Ioo 0 L ∧ m.val i x = c) ∧
      ∀ x, n.val i x ≠ m.val i x → |x-x₀| ≤ w/64 := by
  obtain ⟨x₀,hx⟩ := hs.changes
  have h₀ : x₀ ∈ Icc a b := by
    by_contra hh
    exact hx ((hn.outside x₀ hh).trans (hm.outside x₀ hh).symm)
  obtain ⟨y,c,w,hw,hw',hflat,hsmall⟩ := hs.room
  have hr := hsmall x₀ hx
  have he : m.val i x₀ = c :=
    (hflat x₀ (by linarith only [hr,hw,mul_le_mul_of_nonneg_right hP hw.le])).2
  refine ⟨x₀,c,2*w,h₀,(hm.floor x₀ h₀).trans_eq he,he.symm.trans_le (hm.le i _),
    mul_pos two_pos hw,by linarith only [hw'],?_,?_⟩
  · intro x hh
    refine hflat x ((abs_sub_le _ x₀ _).trans ?_)
    linarith only [hh,hr,hw]
  · intro x hh
    refine (abs_sub_le _ y _).trans ?_
    rw [abs_sub_comm y x₀]
    linarith only [hr,hsmall x hh]

end UniqueCFT.Entropy.Pulse.Variation
end
