module

public import UniqueCFT.Conformal.Pressure.Background

/-!
# A finite collection of changes on one signed rail

All the increments have the same testing algebra. At the next change
the prior ones form a nonnegative background increment, so the mixed
comparison applies. There is no disjointness requirement on supports.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge PulseWord.Algebra UniqueCFT.Modular.Inclusion
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {X : VonNeumannAlgebra H} {w : Profile} {ι : Type*}

theorem outward_sum (K : Kinematics G) (v : Vacuum G.vacuum) (h : MixedCut G)
    (t : Finset ι) (a : ι → Profile) (ha : ∀ i ∈ t, Direction (a i))
    (hw : ∃ C : ℝ, ∀ x, |w x| ≤ C)
    (hp : Apart (oppositeCut G.net (w+∑ i ∈ t, a i)) X) (hx : Approximable X) :
    (∑ i ∈ t, chargeAt G.vacuum (oppositeCut G.net w) (oppositeCut G.net (w+a i)) X) ≤
      chargeAt G.vacuum (oppositeCut G.net w) (oppositeCut G.net (w+∑ i ∈ t, a i)) X := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero_le
  | @insert i t hi ih =>
    have h₁ := ha i (Finset.mem_insert_self _ _)
    have h₂ : ∀ j ∈ t, Direction (a j) := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hs := Direction.sum h₂
    have h₃ := le_add_of_nonneg_right hs.nonneg (a := w)
    have h₄ := le_add_of_nonneg_right h₁.nonneg (a := w + ∑ j ∈ t, a j)
    rw [Finset.sum_insert hi, add_comm (a i), ← add_assoc] at hp
    have hc := outward_mixed K v.unit h (w := w) (by
      rw [add_assoc]
      exact bounded_background hw (hs.add h₁)) h₁ hs hp
    have hm := oppositeCut_mono G.net
    rw [Finset.sum_insert hi, add_comm, Finset.sum_insert hi, add_comm (a i), ← add_assoc,
      v.charge_inclusion (hm h₃) (hm h₄) hp hx]
    exact add_le_add (ih h₂ (hp.mono (hm h₄) le_rfl)) hc

end UniqueCFT.Entropy.Pressure
end
