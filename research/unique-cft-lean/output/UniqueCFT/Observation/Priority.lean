module

public import UniqueCFT.Observation.Order
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel

/-! Uniform priority averaging. Relabeling the cells transports a uniform
order bijectively, so local reflection can be applied after averaging even
when an individual predecessor set is not symmetric. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open Finset
open scoped BigOperators NNRat

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A permutation of the physical labels transports all ranks at once. -/
def Priority.relabel (e : ι ≃ κ) : Priority ι ≃ Priority κ :=
  Equiv.equivCongr e (finCongr (Fintype.card_congr e))

theorem Priority.predecessors_relabel (e : ι ≃ κ) (π : Priority ι) (z : ι) :
    (relabel e π).predecessors (e z) = (π.predecessors z).map e.toEmbedding := by
  ext w
  simp only [mem_predecessors, mem_map_equiv, relabel, Equiv.equivCongr_apply_apply,
    e.symm_apply_apply, Fin.lt_def, finCongr_apply_coe]

variable [DecidableEq ι] [DecidableEq κ]

section Average

variable {A : Type*} [AddCommGroup A] [Module ℚ≥0 A]

/-- The same two masks are used for the entire likelihood contrast in a
single increment. Only the priority is averaged. -/
def averageIncrement (L : Finset ι → A) (z : ι) : A :=
  𝔼 π : Priority ι, cellIncrement L z (π.predecessors z)

/-- Averaging the pathwise identities is exact, even for a family of
dependent random variables. -/
theorem sum_averageIncrement (L : Finset ι → A) :
    ∑ z, averageIncrement L z = L univ - L ∅ := by
  let : Nonempty (Priority ι) := ⟨Fintype.equivFin ι⟩
  unfold averageIncrement
  rw [← Finset.expect_sum_comm]
  simp only [Priority.telescope, Fintype.expect_const]

/-- A comparison of increments needs only masks that exclude the new
cell. The ambient label types may be different. -/
theorem averageIncrement_relabel (e : ι ≃ κ) (L : Finset ι → A) (G : Finset κ → A) (z : ι)
    (h : ∀ S, z ∉ S → cellIncrement L z S = cellIncrement G (e z) (S.map e.toEmbedding)) :
    averageIncrement L z = averageIncrement G (e z) := by
  apply Fintype.expect_equiv (Priority.relabel e)
  intro π
  rw [Priority.predecessors_relabel]
  exact h _ (π.notMem_predecessors z)

theorem averageIncrement_sub (L G : Finset ι → A) (z : ι) :
    averageIncrement (L - G) z = averageIncrement L z - averageIncrement G z := by
  unfold averageIncrement
  rw [← Finset.expect_sub_distrib]
  exact Finset.expect_congr rfl fun π _ => sub_sub_sub_comm _ _ _ _

end Average

variable {Ω : Type*}

theorem averageIncrement_apply (L : Finset ι → Ω → ℝ) (z : ι) (x : Ω) :
    averageIncrement L z x = 𝔼 π : Priority ι, cellIncrement L z (π.predecessors z) x :=
  Finset.expect_apply _ _ _

/-- Averaging over priorities preserves locality and spin parity. -/
theorem averageIncrement_congr (L : Finset ι → Ω → ℝ) (z : ι) {x y : Ω}
    (h : ∀ S, z ∉ S → cellIncrement L z S x = cellIncrement L z S y) :
    averageIncrement L z x = averageIncrement L z y := by
  rw [averageIncrement_apply, averageIncrement_apply]
  exact Finset.expect_congr rfl fun π _ => h _ (π.notMem_predecessors z)

/-- A spatial reflection only has to permute the masks and reverse their
contrast increments. It need not preserve any one revelation order. -/
theorem averageIncrement_reflect (L : Finset ι → Ω → ℝ) (z : ι)
    (e : Equiv.Perm ι) (hz : e z = z) {x y : Ω}
    (h : ∀ S, z ∉ S →
      cellIncrement L z (S.map e.toEmbedding) y = -cellIncrement L z S x) :
    averageIncrement L z y = -averageIncrement L z x := by
  rw [averageIncrement_apply, averageIncrement_apply, ← Finset.expect_neg_distrib]
  symm
  apply Fintype.expect_equiv (Priority.relabel e)
  intro π
  have hp := Priority.predecessors_relabel e π z
  rw [hz] at hp
  rw [hp]
  exact (h _ (π.notMem_predecessors z)).symm

/-- Reflection exchanging the two signed log likelihoods makes the
averaged corrected increment odd. -/
theorem averageIncrement_exchange (P N : Finset ι → Ω → ℝ) (z : ι)
    (e : Equiv.Perm ι) (hz : e z = z) {x y : Ω}
    (hp : ∀ S, P (S.map e.toEmbedding) y = N S x)
    (hn : ∀ S, N (S.map e.toEmbedding) y = P S x) :
    averageIncrement (P - N) z y = -averageIncrement (P - N) z x := by
  apply averageIncrement_reflect _ z e hz
  intro S _
  have he : insert z (S.map e.toEmbedding) = (insert z S).map e.toEmbedding := by
    rw [map_insert, Equiv.coe_toEmbedding, hz]
  simp only [cellIncrement, Pi.sub_apply, he, hp, hn, neg_sub]
  abel

end UniqueCFT.Observation
end
