module

public import UniqueCFT.Lattice.Contact.LayerIntegral

/-! A nonempty set pinned to plus is half the spin weight for the
same set wired with a free common sign. Its signed first moment is the
corresponding wired connection probability times that weight. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS
open RandomCurrent RandomCurrent.Graph
open UniqueCFT.Mixing UniqueCFT.Mirror UniqueCFT.Erasure

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : RandomCurrent.Graph V E) (S : Finset V) {J : Finset V}

/-- Indicator of all spins being plus on the prescribed set. -/
def plusTest (J : Finset V) (σ : V → Bool) : ℝ := if ∀ i ∈ J, σ i = true then 1 else 0

private theorem spin_flip (F : (V → Bool) → ℝ) :
    2 * spinAvg F = spinAvg (fun σ => F σ + F (fun i => !σ i)) := by
  let p : Equiv.Perm (V → Bool) :=
    Function.Involutive.toPerm (fun σ i => !σ i) (by intro σ; funext i; simp)
  have he : (∑ σ : V → Bool, F (fun i => !σ i)) = ∑ σ, F σ := Equiv.sum_comp p F
  rw [spinAvg, spinAvg, Finset.sum_add_distrib, he, ← two_mul, mul_div_assoc]

private theorem plus_test_eq {j : V} (hj : j ∈ J) (σ : V → Bool) :
    plusTest J σ =
      if fkWired ∅ J σ then (if σ j then 1 else 0) else 0 := by
  by_cases hp : ∀ i ∈ J, σ i = true
  · have hw : fkWired ∅ J σ := ⟨by simp, fun x hx y hy => (hp x hx).trans (hp y hy).symm⟩
    rw [plusTest, ite_eq_left hp, ite_eq_left hw, ite_eq_left (hp j hj)]
  · rw [plusTest, ite_eq_right hp]
    split
    · rename_i hw
      exact (ite_eq_right (fun he => hp fun i hi => (hw.2 i hi j hj).trans he)).symm
    · rfl

omit [Fintype V] [DecidableEq V] in
private theorem wired_flip (σ : V → Bool) :
    fkWired ∅ J (fun v => !σ v) ↔ fkWired ∅ J σ := by simp [fkWired]

omit [Fintype V] [DecidableEq E] in
private theorem weight_flip (σ : V → Bool) :
    Mirror.weight g S (fun v => !σ v) = Mirror.weight g S σ := by
  simp only [weight_eq, fieldWeight, zero_mul, add_zero, sgn_neg, mul_neg, neg_mul, neg_neg]

omit [DecidableEq E] in
theorem spinAvg_plus (hj : J.Nonempty) :
    2 * spinAvg (fun σ => Mirror.weight g S σ * plusTest J σ) = fkWiredZ g S (fkWired ∅ J) := by
  obtain ⟨j, hj⟩ := hj
  rw [spin_flip, fkWiredZ]
  apply congrArg spinAvg
  funext σ
  rw [weight_flip]
  simp only [plus_test_eq hj, wired_flip, weight_eq]
  by_cases h : fkWired ∅ J σ <;> cases σ j <;> simp [h]

theorem spinAvg_plus_pair (x : V) (hj : J.Nonempty) :
    2 * spinAvg (fun σ => Mirror.weight g S σ * (plusTest J σ * sgn (σ x))) =
      fkWiredZ g S (fkWired ∅ J) * fkWiredConnection g S {x} J := by
  obtain ⟨j, hj⟩ := hj
  have he : fkWired {x} J = fkWired ∅ J := by funext σ; simp [fkWired]
  rw [fkWiredConnection_eq_wiredPair g S (Finset.mem_singleton_self x) hj, he,
    mul_div_cancel₀ _ (fkWiredZ_pos _ _ (fkWired_nonempty _ _)).ne', spin_flip]
  apply congrArg spinAvg
  funext σ
  rw [weight_flip]
  simp only [plus_test_eq hj, wired_flip, weight_eq, sgn_neg]
  by_cases h : fkWired ∅ J σ <;> cases σ j <;> simp [h, sgn]

end UniqueCFT.Contact
end
