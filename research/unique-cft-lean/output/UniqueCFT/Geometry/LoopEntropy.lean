module

public import UniqueCFT.Geometry.LoopReading

/-! Entropy identities on a loop with zero straight length. Both old
outer pieces are empty, so all mixed differences are ordinary conditional
mutual informations. The equalities are finite and precede any limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Set

variable {X : Type*}

/-- Mutual information and conditional mutual information in terms of
the same entropy function. Purity is used only in closing the loop. -/
def mutualInfo (S : Set X → ℝ) (U V : Set X) : ℝ := S U + S V - S (U ∪ V)

def conditional (S : Set X → ℝ) (H U V : Set X) : ℝ :=
  S (H ∪ U) + S (H ∪ V) - S H - S (H ∪ U ∪ V)

/-- A segment with the two possible endpoint additions. -/
structure Segment (X : Type*) where
  base : Set X
  left : Set X
  right : Set X

def Segment.info (p : Segment X) (S : Set X → ℝ) : ℝ :=
  conditional S p.base p.left p.right

/-- Entropies of the four segments of lengths j−1, j, j, j+1 in units
of π/8. The angular entropy F is evaluated on the same lattice. -/
structure Segment.Steps (p : Segment X) (S : Set X → ℝ) (F : ℕ → ℝ) (j : ℕ) : Prop where
  base : S p.base = F (j - 1)
  left : S (p.base ∪ p.left) = F j
  right : S (p.base ∪ p.right) = F j
  both : S (p.base ∪ p.left ∪ p.right) = F (j + 1)

theorem Segment.Steps.diff {p : Segment X} {S : Set X → ℝ} {F : ℕ → ℝ} {j : ℕ}
    (h : p.Steps S F j) : p.info S = 2 * F j - F (j - 1) - F (j + 1) := by
  rw [Segment.info, conditional, h.left, h.right, h.base, h.both]
  ring

/-- The finite sum telescopes to the first increment and eight mixed
differences. The final coefficient and the first coefficient are 1 and 8. -/
theorem loop_telescope (F : ℕ → ℝ) :
    2 * (F 12 - F 4) = 16 * (F 4 - F 3) -
      2 * ∑ j ∈ Finset.Ico (4 : ℕ) 12, (12 - (j : ℝ)) * (2 * F j - F (j - 1) - F (j + 1)) := by
  rw [show Finset.Ico (4 : ℕ) 12 = ({4, 5, 6, 7, 8, 9, 10, 11} : Finset ℕ) by decide]
  norm_num
  ring

/-- The two short segments U and V and their two complementary gaps
form the annulus. The sets and the entropy can be abstract, permitting
the same argument after a common angular or translation average. -/
structure LoopEntropy (X : Type*) where
  S : Set X → ℝ
  pure : ∀ A, S Aᶜ = S A
  F : ℝ → ℝ
  inside : Set X
  outside : Set X
  U : Set X
  V : Set X
  gap₁ : Set X
  gap₂ : Set X
  cover : U ∪ V ∪ gap₁ ∪ gap₂ = (inside ∪ outside)ᶜ
  short₁ : S U = F (4 * angleWidth)
  short₂ : S V = F (4 * angleWidth)
  long₁ : S (U ∪ V ∪ gap₁) = F (12 * angleWidth)
  long₂ : S (U ∪ V ∪ gap₂) = F (12 * angleWidth)
  piece : ℕ → Segment X
  steps : ∀ j ∈ Finset.Ico (4 : ℕ) 12, (piece j).Steps S (fun i => F (i * angleWidth)) j

namespace LoopEntropy

/-- The two separated mutual informations less the annular gap interaction. -/
def contact (q : LoopEntropy X) : ℝ :=
  mutualInfo q.S q.U q.V + mutualInfo q.S q.inside q.outside -
    conditional q.S (q.U ∪ q.V) q.gap₁ q.gap₂

/-- J* from the complete zero-length loop. -/
def observable (q : LoopEntropy X) : ℝ :=
  q.contact - 2 * ∑ j ∈ Finset.Ico (4 : ℕ) 12, (12 - (j : ℝ)) * (q.piece j).info q.S

theorem close (q : LoopEntropy X) :
    q.S q.inside + q.S q.outsideᶜ =
      2 * (q.F (12 * angleWidth) - q.F (4 * angleWidth)) + q.contact := by
  rw [contact, mutualInfo, mutualInfo, conditional, q.short₁, q.short₂, q.long₁, q.long₂, q.cover,
    q.pure, q.pure]
  ring

/-- The entire unrenormalized disk sum uses only a single increment
of F and the observable J*. -/
theorem disk_sum (q : LoopEntropy X) :
    q.S q.inside + q.S q.outsideᶜ =
      16 * (q.F (4 * angleWidth) - q.F (3 * angleWidth)) + q.observable := by
  let f (i : ℕ) := q.F (i * angleWidth)
  have h := loop_telescope f
  rw [← show (∑ j ∈ Finset.Ico (4 : ℕ) 12, (12 - (j : ℝ)) * (q.piece j).info q.S) =
      ∑ j ∈ Finset.Ico (4 : ℕ) 12, (12 - (j : ℝ)) * (2 * f j - f (j - 1) - f (j + 1)) from
      Finset.sum_congr rfl fun j hj => congrArg (_ * ·) (q.steps j hj).diff] at h
  norm_num [f] at h
  rw [q.close, h, observable]
  ring

end LoopEntropy
end UniqueCFT.Geometry
end
