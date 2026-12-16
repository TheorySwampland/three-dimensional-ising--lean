module

public import UniqueCFT.Lattice.Report.Arc.Separation.Position
import Mathlib.Tactic.Positivity

/-! Splitting a two-scale estimate into complementary regimes.
On a diagonal scale one can absorb the growth degree in the
arbitrary decay order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Separation

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {ι : Type*} {s : Scale ι} {A : Type} [CommRing A] [Algebra ℝ A]

theorem Scale.split {f : ι → ℝ} (P : ι → Prop)
    (h : (s.pull (Subtype.val : Subtype P → ι)).Bound (fun i => f i.val))
    (k : (s.pull (Subtype.val : {i // ¬P i} → ι)).Bound (fun i => f i.val)) :
    s.Bound f := by
  obtain ⟨Q,hQ⟩ := h
  obtain ⟨D,hD⟩ := k
  refine ⟨max Q D,fun N => ?_⟩
  obtain ⟨C,hC,hc⟩ := hQ N
  obtain ⟨B,hB,hb⟩ := hD N
  refine ⟨max C B,hC.trans (le_max_left _ _),fun i => ?_⟩
  by_cases hi : P i
  · exact (hc ⟨i,hi⟩).trans (mul_le_mul (le_max_left _ _)
      (pow_le_pow_right₀ (s.wide i) (le_max_left _ _))
      (pow_nonneg (s.extent_pos i).le _) (hC.trans (le_max_left _ _)))
  exact (hb ⟨i,hi⟩).trans (mul_le_mul (le_max_right _ _)
    (pow_le_pow_right₀ (s.wide i) (le_max_right _ _))
    (pow_nonneg (s.extent_pos i).le _) (hC.trans (le_max_left _ _)))

theorem Scale.Value.split {f : ι → A} (P : ι → Prop)
    (h : (s.pull (Subtype.val : Subtype P → ι)).Value (fun i => f i.val))
    (k : (s.pull (Subtype.val : {i // ¬P i} → ι)).Value (fun i => f i.val)) :
    s.Value f := fun l => Scale.split P (h l) (k l)

theorem Scale.Bound.transfer {f : ι → ℝ} {t : Scale ι} (h : s.Bound f)
    (he : s.extent = s.gap) (ht : ∀ i, t.gap i ≤ s.gap i) : t.Bound f := by
  obtain ⟨Q,hQ⟩ := h
  refine ⟨0,fun N => ?_⟩
  obtain ⟨C,hC,hc⟩ := hQ (N+Q)
  refine ⟨C,hC,fun i => ?_⟩
  have hu := hc i
  rw [he,pow_add,mul_right_comm] at hu
  rw [pow_zero,mul_one]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (t.gap_pos i).le (ht i) N)
    (abs_nonneg _)).trans (le_of_mul_le_mul_right hu (pow_pos (s.gap_pos i) Q))

theorem Scale.Value.transfer {f : ι → A} {t : Scale ι} (h : s.Value f)
    (he : s.extent = s.gap) (ht : ∀ i, t.gap i ≤ s.gap i) : t.Value f :=
  fun l => (h l).transfer he ht

def diagonal (j : ι → ℕ) : Scale ι :=
  ⟨fun i => 1+(j i:ℝ),fun i => 1+(j i:ℝ),
    fun _ => le_add_of_nonneg_right (Nat.cast_nonneg _),
    fun _ => le_add_of_nonneg_right (Nat.cast_nonneg _)⟩

theorem diagonal_short (j : ι → ℕ) : Short (diagonal j) j := by
  refine ((diagonal j).power 1).le fun i => ?_
  rw [Nat.abs_cast,pow_one]
  exact le_add_of_nonneg_left zero_le_one

theorem diagonal_near (j : ι → ℕ) : near (diagonal j) j :=
  ⟨1,zero_le_one,fun _ => by rw [one_mul]; exact le_rfl⟩

end UniqueCFT.Report.Arc.Separation
end
