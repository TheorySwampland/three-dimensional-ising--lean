module

public import UniqueCFT.Lattice.Wiring.Pair
public import UniqueCFT.Lattice.ExternalField.Pinning

/-!
# The infinite-strength limit of a pair of wires

The common exponential normalization cancels. The equal-sign block
weight is always positive, even for overlapping supports. This yields
the exact wired correlation and transfers finite-strength estimates.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Wiring

open Filter Topology ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open UniqueCFT.Mixing
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Weight of a prescribed pair of constant signs, without normalization. -/
def signWeight (J : V → V → ℝ) (U W : Finset V) (a b : Bool) : ℝ :=
  blockWeight J 0 U W (fun _ => a) (fun _ => b)

/-- Correlation of two free terminal signs when each block is internally
aligned. The two blocks are allowed to intersect. -/
def wiredCorrelation (J : V → V → ℝ) (U W : Finset V) : ℝ :=
  bias (signWeight J U W true true) (signWeight J U W true false)

theorem signWeight_same_pos (J : V → V → ℝ) (U W : Finset V) (a : Bool) :
    0 < signWeight J U W a a := by
  unfold signWeight blockWeight
  apply Finset.sum_pos'
  · intro σ _
    split
    · exact (mass_pos _ _ _).le
    · exact le_rfl
  · exact ⟨fun _ => a, Finset.mem_univ _, by simp [mass_pos]⟩

theorem signWeight_flip (J : V → V → ℝ) (U W : Finset V) (a b : Bool) :
    signWeight J U W (!a) (!b) = signWeight J U W a b := by
  have ht := tendsto_part_blockWeight J 0 U W
  refine tendsto_nhds_unique ((ht (!a) (!b)).congr ?_) (ht a b)
  intro t
  simp only [sgn_neg, neg_mul, pinField_neg, zero_add, ← neg_add, part_neg]

/-- The actual correlation of the two free terminal signs is the limit of
their correlations in finite nonnegative fields. -/
theorem tendsto_wirePair (J : V → V → ℝ) (U W : Finset V) :
    Tendsto (fun t => wirePair J (pinField U t) (pinField W t)) atTop
      (𝓝 (wiredCorrelation J U W)) := by
  have ht := tendsto_part_blockWeight J 0 U W
  have hp := ht true true
  have hm := ht true false
  have hz := add_pos_of_pos_of_nonneg (signWeight_same_pos J U W true)
    (blockWeight_nonneg J 0 U W (fun _ => true) (fun _ => false))
  refine ((hp.sub hm).div (hp.add hm) hz.ne').congr ?_
  intro t
  have hn : 0 < pinNorm U W t := Real.exp_pos _
  simp only [Pi.div_apply, show sgn true = 1 from rfl, show sgn false = -1 from rfl,
    one_mul, neg_one_mul, pinField_neg, zero_add, ← sub_eq_add_neg, wirePair,
    ← mul_sub, ← mul_add, mul_div_mul_left _ _ hn.ne']

theorem wiredCorrelation_le {J : V → V → ℝ} {U W : Finset V} {M : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → wirePair J (pinField U t) (pinField W t) ≤ M) :
    wiredCorrelation J U W ≤ M := by
  apply le_of_tendsto (tendsto_wirePair J U W)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact h t ht

theorem wiredCorrelation_nonneg {J : V → V → ℝ} (hJ : ∀ i j, 0 ≤ J i j)
    (U W : Finset V) : 0 ≤ wiredCorrelation J U W := by
  apply ge_of_tendsto (tendsto_wirePair J U W)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact wirePair_nonneg hJ (pinField_nonneg _ ht) (pinField_nonneg _ ht)

theorem wiredCorrelation_le_one (J : V → V → ℝ) (U W : Finset V) :
    wiredCorrelation J U W ≤ 1 :=
  wiredCorrelation_le fun _ _ => (wirePair_lt_one _ _ _).le

theorem wiredCorrelation_lt_one (J : V → V → ℝ) {U W : Finset V}
    (hd : Disjoint U W) : wiredCorrelation J U W < 1 := by
  have h₁ : 0 < signWeight J U W true true := signWeight_same_pos J U W true
  have h₂ : 0 < signWeight J U W true false := blockWeight_pos J 0 U W hd _ _
  rw [wiredCorrelation, bias, div_lt_one (add_pos h₁ h₂)]
  exact (sub_lt_self _ h₂).trans (lt_add_of_pos_right _ h₂)

theorem wiredCorrelation_comm (J : V → V → ℝ) (U W : Finset V) :
    wiredCorrelation J U W = wiredCorrelation J W U :=
  tendsto_nhds_unique ((tendsto_wirePair J U W).congr fun _ => wirePair_comm _ _ _)
    (tendsto_wirePair J W U)

theorem wiredCorrelation_mono {J : V → V → ℝ} (hJ : ∀ i j, 0 ≤ J i j)
    {U W S T : Finset V} (hU : U ⊆ S) (hW : W ⊆ T) :
    wiredCorrelation J U W ≤ wiredCorrelation J S T := by
  apply le_of_tendsto_of_tendsto (tendsto_wirePair J U W) (tendsto_wirePair J S T)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have step {A B : Finset V} (h : A ⊆ B) : pinField A t ≤ pinField B t := by
    intro i
    by_cases hi : i ∈ A
    · simp [pinField, hi, h hi]
    · simpa only [pinField, ite_eq_right hi, Pi.zero_apply] using pinField_nonneg B ht i
  exact wirePair_mono hJ (pinField_nonneg _ ht) (pinField_nonneg _ ht) (step hU) (step hW)

end UniqueCFT.Wiring
end
