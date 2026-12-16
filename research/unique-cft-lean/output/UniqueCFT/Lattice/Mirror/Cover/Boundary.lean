module

public import UniqueCFT.Lattice.Mirror.Cover.Dyadic
public import UniqueCFT.Lattice.Mirror.Cover.Weight

/-! The mirror patch cover of the positive half of a lattice boundary.
The same surface centers work for every choice of spin law. The scale of
an individual patch leaves a prescribed buffer before the mirror. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.BoxHit Wiring Cover

/-- Dyadic patch bound (11). The height-normalized sum is linear in
the radius in units of the inverse square root of the density. -/
theorem exists_patch_cover (ν : CriticalState) (M : ℕ) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 0 < r → ∀ i : Fin 3, ∃ P : Finset (Site × ℕ),
      (∀ x : Site, latticeRadius x = r → 0 < x i →
        ∃ p ∈ P, latticeRadius (x - p.1) ≤ p.2) ∧
      (∀ p ∈ P, 0 < p.1 i ∧ latticeRadius p.1 = r ∧ M * p.2 ≤ (p.1 i).toNat) ∧
      (∑ p ∈ P, (p.1 i : ℝ) / patchScale ν p.2) ≤
        C * r / Real.sqrt (density ν r) := by
  classical
  obtain ⟨A, hA, hcomp⟩ := exists_patch_ratio ν
  have hc := bandConstant_pos M
  refine ⟨8 * bandConstant M * A, by positivity, ?_⟩
  intro r hr i
  choose! T hcover hcenter hcount using fun k (hk : k ∈ levels r) =>
    exists_band_cover hM (by positivity) ((mem_levels hr).mp hk) i
  refine ⟨(levels r).biUnion T, ?_, ?_, ?_⟩
  · intro x hx hi
    obtain ⟨k, hk, hband⟩ := exists_level hr hx hi
    obtain ⟨p, hp, hp'⟩ := hcover k hk x hband
    exact ⟨p, Finset.mem_biUnion.mpr ⟨k, hk, hp⟩, hp'⟩
  · intro p hp
    obtain ⟨k, hk, hkp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨⟨he, hlo, _⟩, hs⟩ := hcenter k hk p hkp
    have ht : 0 < (2 : ℕ) ^ k := by positivity
    refine ⟨by omega, he, ?_⟩
    rw [hs]
    exact (Nat.mul_div_le _ _).trans hlo
  · have hd : (levels r : Set ℕ).PairwiseDisjoint T := by
      intro k hk l hl hne
      apply Finset.disjoint_left.mpr
      intro p hk' hl'
      exact hne ((hcenter k hk p hk').1.level.symm.trans (hcenter l hl p hl').1.level)
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (density_pos ν hr)), Finset.sum_biUnion hd,
      Finset.sum_mul]
    refine (Finset.sum_le_sum (fun k hk => band_weight (by positivity)
      ((mem_levels hr).mp hk) hA hcomp (hcenter k hk) (hcount k hk))).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sqrt_level_sum hr)
      (show 0 ≤ 2 * (bandConstant M : ℝ) * A * r by positivity)).trans_eq (by ring)

end UniqueCFT.Mirror
end
