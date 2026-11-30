module
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Local adaptation of the pinned Atlas statistical-mechanics development.
Only declarations required for the finite torus covariance and Green bound are included. -/


public import Mathlib
public import Code.Lattice.HypercubicLattice

@[expose] public section
open Set Finset Filter Topology

namespace StatMech

namespace Lattice


noncomputable def boxSV_boxF (d n : ℕ) : Finset (Site d) :=
  Fintype.piFinset (fun _ => Finset.Icc (-(n : ℤ)) n)

theorem boxSV_mem_boxF {d n : ℕ} {x : Site d} :
    x ∈ boxSV_boxF d n ↔ ∀ i, x i ∈ Finset.Icc (-(n : ℤ)) n := by
  unfold boxSV_boxF; rw [Fintype.mem_piFinset]


theorem boxSV_coe_boxF (d n : ℕ) : ↑(boxSV_boxF d n) = box d n := by
  ext x
  rw [Finset.mem_coe, boxSV_mem_boxF, mem_box]
  constructor
  · intro h i; have := h i; rw [Finset.mem_Icc] at this; omega
  · intro h i; rw [Finset.mem_Icc]; have := h i; omega


theorem boxSV_card_boxF (d n : ℕ) : (boxSV_boxF d n).card = (2 * n + 1) ^ d := by
  unfold boxSV_boxF
  rw [Fintype.card_piFinset,
    Finset.prod_congr rfl (fun i _ => by rw [Int.card_Icc])]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1; omega

theorem boxSV_boxF_subset (d : ℕ) {m n : ℕ} (h : m ≤ n) :
    boxSV_boxF d m ⊆ boxSV_boxF d n := by
  intro x hx
  rw [boxSV_mem_boxF] at *
  intro i; have := hx i; rw [Finset.mem_Icc] at *; omega


noncomputable def boxSV_vbF (d n : ℕ) : Finset (Site d) :=
  boxSV_boxF d n \ boxSV_boxF d (n - 1)

theorem boxSV_coe_vbF (d n : ℕ) : ↑(boxSV_vbF d n) = vertexBoundary d n := by
  unfold boxSV_vbF vertexBoundary
  rw [Finset.coe_sdiff, boxSV_coe_boxF, boxSV_coe_boxF]

theorem boxSV_vbF_eq_toFinset (d n : ℕ) :
    boxSV_vbF d n = (vertexBoundary_finite d n).toFinset := by
  apply Finset.coe_injective
  rw [boxSV_coe_vbF, Set.Finite.coe_toFinset]


noncomputable def boxSV_boundaryCard (d n : ℕ) : ℕ :=
  (vertexBoundary_finite d n).toFinset.card


theorem boxSV_boundary_card (d n : ℕ) (hn : 1 ≤ n) :
    boxSV_boundaryCard d n = (2 * n + 1) ^ d - (2 * n - 1) ^ d := by
  unfold boxSV_boundaryCard
  rw [← boxSV_vbF_eq_toFinset, boxSV_vbF,
    Finset.card_sdiff_of_subset (boxSV_boxF_subset d (Nat.sub_le n 1)),
    boxSV_card_boxF, boxSV_card_boxF]
  congr 2
  omega


theorem boxSV_pow_sub_pow_le (a b : ℝ) (ha : 0 ≤ b) (hab : b ≤ a) (d : ℕ) :
    a ^ d - b ^ d ≤ (a - b) * (d * a ^ (d - 1)) := by
  have key : a ^ d - b ^ d = (∑ i ∈ range d, a ^ i * b ^ (d - 1 - i)) * (a - b) :=
    (geom_sum₂_mul a b d).symm
  rw [key, mul_comm (a - b)]
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  calc (∑ i ∈ range d, a ^ i * b ^ (d - 1 - i)) ≤ ∑ _i ∈ range d, a ^ (d - 1) := by
            apply Finset.sum_le_sum
            intro i hi
            rw [Finset.mem_range] at hi
            have hb0 : (0 : ℝ) ≤ a := le_trans ha hab
            calc a ^ i * b ^ (d - 1 - i) ≤ a ^ i * a ^ (d - 1 - i) := by
                  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hb0 i)
                  exact pow_le_pow_left₀ ha hab (d - 1 - i)
              _ = a ^ (i + (d - 1 - i)) := by rw [pow_add]
              _ = a ^ (d - 1) := by congr 1; omega
        _ = d * a ^ (d - 1) := by rw [Finset.sum_const, card_range]; ring
end Lattice

end StatMech


end
