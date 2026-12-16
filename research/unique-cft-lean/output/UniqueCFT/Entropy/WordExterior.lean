module

public import UniqueCFT.Entropy.WordTransport
import Mathlib.Tactic.Linarith

/-!
# An outward change of one wedge

Let `A₁ ≤ A₀` be the two segment tubes, `L` and `R` their fixed exterior
arms and `B` the fixed opposite wedge with the tails attached. Enlarging
the moving wedge from `U₀` to `U₁` shrinks the segment tube. The exterior
loss has two successive terms, one at each end disk.

Both the small and large exterior algebras are needed. A segment
commutant identity by itself is insufficient to detach the arms.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Geometry of a one-sided change at fixed end disks. -/
structure Wedge (G : Gain H) where
  L : VonNeumannAlgebra H
  R : VonNeumannAlgebra H
  D : VonNeumannAlgebra H
  E : VonNeumannAlgebra H
  A₀ : VonNeumannAlgebra H
  A₁ : VonNeumannAlgebra H
  U₀ : VonNeumannAlgebra H
  U₁ : VonNeumannAlgebra H
  B : VonNeumannAlgebra H
  left_disk : D ≤ A₁
  right_disk : E ≤ A₁
  shrink : A₁ ≤ A₀
  grow : U₀ ≤ U₁
  arms : Apart L R
  left : Apart A₀ L
  right : Apart A₀ R
  opposite : Apart U₁ B
  wedge_arms : Apart U₁ (join L R)
  fixed_arms : Apart B (join L R)
  test_left : G.test L
  test_right : G.test R
  test_arms : G.test (join L R)
  test_fixed : G.test B
  segment₀ : A₀ = cap (join U₀ B) (join L R)
  segment₁ : A₁ = cap (join U₁ B) (join L R)
  whole₀ : cap A₀ (join L R) = join U₀ B
  whole₁ : cap A₁ (join L R) = join U₁ B

namespace Wedge

variable {G : Gain H} (w : Wedge G)

/-- The two merges left after the segment and both arms have each been
merged internally. -/
def exterior (A : VonNeumannAlgebra H) : ℝ≥0∞ :=
  G.fee w.D A w.L + G.fee w.E (join A w.L) w.R

def capped : ℝ≥0∞ := G.fee w.U₀ w.U₁ w.B

def total : ℝ≥0∞ := G.fee w.U₀ w.U₁ (join w.B (join w.L w.R))

theorem exterior_add (h : G.Chain) :
    w.exterior w.A₀ = w.exterior w.A₁ + G.fee w.A₁ w.A₀ (join w.L w.R) := by
  have e₁ := h.inclusion w.left_disk w.shrink w.left w.test_left
  have e₂ := h.inclusion (w.right_disk.trans (le_join_left _ w.L))
    (join_mono w.shrink le_rfl) (w.right.join_left w.arms) w.test_right
  have e₃ := h.split w.shrink w.left w.right w.arms w.test_left w.test_right
  unfold exterior
  rw [e₁, e₂, e₃]
  ac_rfl

theorem closed₀ : ClosedOver w.A₀ (join w.L w.R) := by
  rw [w.segment₀]
  exact closed_cap ((w.wedge_arms.mono w.grow le_rfl).join_left w.fixed_arms)

theorem closed₁ : ClosedOver w.A₁ (join w.L w.R) := by
  rw [w.segment₁]
  exact closed_cap (w.wedge_arms.join_left w.fixed_arms)

theorem total_add (h : G.Chain) (hd : G.Dual) :
    w.total = w.capped + G.fee w.A₁ w.A₀ (join w.L w.R) := by
  have e := Gain.Dual.eq hd w.shrink (w.left.join_right w.right)
    w.test_arms w.closed₁ w.closed₀
  rw [w.whole₀, w.whole₁] at e
  unfold total capped
  rw [h.split w.grow w.opposite w.wedge_arms w.fixed_arms w.test_fixed w.test_arms, e]

/-- The replacement cancellation in additive form, including infinite
values. -/
theorem balance (h : G.Chain) (hd : G.Dual) :
    w.exterior w.A₀ + w.capped = w.exterior w.A₁ + w.total := by
  rw [w.exterior_add h, w.total_add h hd]
  ac_rfl

/-- Finiteness is required only on the right of the additive identity. -/
theorem balance_real (h : G.Chain) (hd : G.Dual)
    (he : w.exterior w.A₁ ≠ ⊤) (ht : w.total ≠ ⊤) :
    (w.exterior w.A₀).toReal + w.capped.toReal =
      (w.exterior w.A₁).toReal + w.total.toReal := by
  have hf : w.exterior w.A₀ + w.capped ≠ ⊤ := by
    rw [w.balance h hd]
    exact ENNReal.add_ne_top.mpr ⟨he, ht⟩
  obtain ⟨he₀, hc⟩ := ENNReal.add_ne_top.mp hf
  rw [← ENNReal.toReal_add he₀ hc, ← ENNReal.toReal_add he ht, w.balance h hd]

end Wedge

/-- Exterior merger cost and signed cap correction for a placement. -/
structure Reading where
  loss : ℝ
  signed : ℝ

def Reading.adjusted (s : Reading) : ℝ := s.loss - s.signed

namespace Wedge

variable {G : Gain H} {w : Wedge G} {s t : Reading}

/-- The observed cap change has the orientation of the moving wedge.
The two shapes need only be valid tube segments with fixed end disks. -/
structure Measures (w : Wedge G) (s t : Reading) : Prop where
  before : s.loss = (w.exterior w.A₀).toReal
  after : t.loss = (w.exterior w.A₁).toReal
  signed : t.signed = s.signed + w.capped.toReal
  finite_after : w.exterior w.A₁ ≠ ⊤
  finite_total : w.total ≠ ⊤

theorem Measures.difference (hm : w.Measures s t) (h : G.Chain) (hd : G.Dual) :
    s.adjusted - t.adjusted = w.total.toReal := by
  unfold Reading.adjusted
  rw [hm.before, hm.after, hm.signed]
  linarith only [w.balance_real h hd hm.finite_after hm.finite_total]

end Wedge
end UniqueCFT.Entropy.PulseWord.Algebra
end
