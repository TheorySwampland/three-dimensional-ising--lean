module

public import UniqueCFT.Entropy.WordAlgebra
public import UniqueCFT.Entropy.WordCut

/-!
# Moving an inclusion increment through a cut

The input is a nonnegative extended increment on concrete von Neumann
algebras. The two chain rules, conditional symmetry and a one-sided
commutant estimate are separate analytic inputs. No finiteness is needed
to obtain the merge identity or exact duality on relatively closed pairs.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P Q T X Y : VonNeumannAlgebra H}

/-- `test` marks algebras admitting the required inner approximations.
`fee P Q X` measures the increase from `P` to `Q` as seen by `X`. -/
structure Gain (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  test : VonNeumannAlgebra H → Prop
  fee : VonNeumannAlgebra H → VonNeumannAlgebra H → VonNeumannAlgebra H → ℝ≥0∞

namespace Gain

variable {G : Gain H}

/-- The two purely additive forms of the chain rule. -/
structure Chain (G : Gain H) : Prop where
  inclusion : ∀ {P Q T X}, P ≤ Q → Q ≤ T → Apart T X → G.test X →
    G.fee P T X = G.fee P Q X + G.fee Q T X
  split : ∀ {P Q X Y}, P ≤ Q → Apart Q X → Apart Q Y → Apart X Y → G.test X → G.test Y →
    G.fee P Q (join X Y) = G.fee P Q X + G.fee (join P X) (join Q X) Y

/-- The one-sided inequality obtained by taking the commutant with a
finite-side test. -/
def Dual (G : Gain H) : Prop :=
  ∀ {P Q X}, P ≤ Q → Apart Q X → G.test X →
    G.fee (cap Q X) (cap P X) X ≤ G.fee P Q X

/-- Conditional information of the two arms at their common disk. -/
def info (G : Gain H) (L D R : VonNeumannAlgebra H) : ℝ≥0∞ :=
  G.fee D (join D L) R

def Symmetric (G : Gain H) : Prop :=
  ∀ {L D R}, G.test L → G.test R → Apart L D → Apart L R → Apart D R →
    G.info L D R = G.info R D L

/-- A cut in which both arms can serve as finite-side tests. -/
def cut (G : Gain H) : Cut (VonNeumannAlgebra H) ℝ≥0∞ :=
  ⟨join, fun P Q => Apart P Q ∧ G.test P ∧ G.test Q, G.info⟩

theorem Chain.cut_chain (h : G.Chain) (hs : G.Symmetric) : G.cut.Chain where
  split {l b u r} hf := by
    have e := h.split (le_join_left b l)
      (Apart.join_left hf.bu.1 hf.lu.1) (Apart.join_left hf.br.1 hf.lr.1)
      hf.ur.1 hf.ur.2.1 hf.ur.2.2
    rw [join_assoc b l u, join_comm l u, ← join_assoc b u l] at e
    exact e
  swap hf :=
    hs hf.lr.2.1 hf.lr.2.2 (Apart.join_right hf.lb.1 hf.lu.1) hf.lr.1
      (Apart.join_left hf.br.1 hf.ur.1)

theorem Chain.mergeLaw {α : Type*} {d : List α → List α → ℝ≥0∞}
    (h : G.Chain) (hs : G.Symmetric) (hr : G.cut.Realizes d) (hf : ∀ p q, d p q ≠ ⊤) :
    MergeLaw (fun p q => (d p q).toReal) :=
  hr.mergeLaw_toReal (h.cut_chain hs) hf

/-- On closed inclusions the one-sided estimate is an exact equality. -/
theorem Dual.eq (hd : G.Dual) (hpq : P ≤ Q) (hq : Apart Q X) (hx : G.test X)
    (cp : ClosedOver P X) (cq : ClosedOver Q X) :
    G.fee (cap Q X) (cap P X) X = G.fee P Q X := by
  refine le_antisymm (hd hpq hq hx) ?_
  have e := hd (cap_anti hpq X) (cap_apart P X) hx
  rwa [cp.cap_cap_eq, cq.cap_cap_eq] at e

/-- The cap forgets exactly the possible failure of relative closure. -/
theorem Dual.closed_fee (hd : G.Dual) (hpq : P ≤ Q) (hq : Apart Q X) (hx : G.test X) :
    G.fee (cap (cap P X) X) (cap (cap Q X) X) X = G.fee (cap Q X) (cap P X) X :=
  hd.eq (cap_anti hpq X) (cap_apart P X) hx (closed_cap hq) (closed_cap (hq.mono hpq le_rfl))

/-- A finite exterior increment propagates zero cost for the additional
relative commutant. Finiteness of either absolute mutual information is
unnecessary. -/
theorem Chain.zero_of_closed (h : G.Chain) (hd : G.Dual) (hpq : P ≤ Q)
    (hq : Apart Q X) (hx : G.test X) (cp : ClosedOver P X)
    (hf : G.fee (cap Q X) (cap P X) X ≠ ⊤) :
    G.fee Q (cap (cap Q X) X) X = 0 := by
  have e := hd.closed_fee hpq hq hx
  rw [cp.cap_cap_eq, h.inclusion hpq (le_cap_cap hq) (cap_apart _ _) hx] at e
  have hn := (ENNReal.add_ne_top.mp (e.symm ▸ hf : G.fee P Q X +
    G.fee Q (cap (cap Q X) X) X ≠ ⊤)).1
  apply le_antisymm _ zero_le
  apply ENNReal.le_of_add_le_add_left hn
  rw [add_zero, e]
  exact hd hpq hq hx

end Gain
end UniqueCFT.Entropy.PulseWord.Algebra
end
