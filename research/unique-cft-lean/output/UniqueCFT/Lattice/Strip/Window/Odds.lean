module

public import UniqueCFT.Lattice.Strip.Window.OddsPlane
public import UniqueCFT.Lattice.Narrow.Separation

/-! Physical conditional likelihood bounds. The near record has bounded
diameter and the far record has positive separation. No size or shape
condition is imposed on the intervening record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Likelihood

open Entropy Narrow QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {D : ℝ} {A : Set ℂ}

/-- The uniform constant and the mesh threshold depend only on the
diameter of the first region and its physical separation from the other
measurement. The frame, near and far sets, and pins may all vary. -/
theorem exists_ratio_diameter (ν : CriticalState) (L : ℝ) (hD : 0 < D) :
    ∃ η C : ℝ, 0 < η ∧ 1 ≤ C ∧
      ∀ {a : ℝ} {ω : Circle × ℂ} {S E F : Finset PlaneSite}, 0 < a → a ≤ η →
        (∀ i ∈ S, ∀ j ∈ S, dist (a • Sweep.position ω i) (a • Sweep.position ω j) ≤ L) →
        (∀ i ∈ S, ∀ j ∈ F, D ≤ a * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ)) →
        ∀ x, 1 ≤ C * ratio (planeLaw ν) S E F x ∧ ratio (planeLaw ν) S E F x ≤ C := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (L / D))
  have hk' : 0 < k := by exact_mod_cast ((le_max_left 0 (L / D)).trans_lt hk)
  obtain ⟨b, C, hb, hC, h⟩ := exists_ratio_lattice ν k hk'
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b from hb)
  refine ⟨D / b, C, div_pos hD hb', hC, ?_⟩
  intro a ω S E F ha hη hs hf x
  let R := ⌈D / a⌉₊
  have hR : D ≤ a * R := (div_le_iff₀' ha).mp (Nat.le_ceil _)
  have hbR : b ≤ R :=
    Nat.cast_le.mp (le_of_mul_le_mul_left (((le_div_iff₀ hb').mp hη).trans hR) ha)
  have hgap (i) (hi : i ∈ S) (j) (hj : j ∈ F) :
      R ≤ latticeRadius (planeEmbed j - planeEmbed i) :=
    Nat.ceil_le.mpr ((div_le_iff₀' ha).mpr (hf i hi j hj))
  have hnear : ∃ o : Site, ∀ i ∈ S, latticeRadius (planeEmbed i - o) ≤ k * R := by
    rcases S.eq_empty_or_nonempty with he | ⟨j, hj⟩
    · exact ⟨0, by simp [he]⟩
    refine ⟨planeEmbed j, fun i hi => ?_⟩
    have hl := (div_le_iff₀ hD).mp ((le_max_right 0 (L / D)).trans hk.le)
    have hu := (radius_le_distance ha ω i j).trans ((hs i hi j hj).trans
      (hl.trans (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg k))))
    rw [mul_left_comm (k : ℝ)] at hu
    exact_mod_cast le_of_mul_le_mul_left hu ha
  obtain ⟨o, ho⟩ := hnear
  exact h o R hbR S F ho hgap E x

theorem exists_ratio_bound (ν : CriticalState) (hA : Bornology.IsBounded A) (hD : 0 < D) :
    ∃ η C : ℝ, 0 < η ∧ 1 ≤ C ∧
      ∀ {a : ℝ} {ω : Circle × ℂ} {S E F : Finset PlaneSite}, 0 < a → a ≤ η →
        (∀ i ∈ S, a • Sweep.position ω i ∈ A) →
        (∀ i ∈ S, ∀ j ∈ F, D ≤ a * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ)) →
        ∀ x, 1 ≤ C * ratio (planeLaw ν) S E F x ∧ ratio (planeLaw ν) S E F x ≤ C := by
  obtain ⟨L, hL⟩ := Metric.isBounded_iff.mp hA
  obtain ⟨η, C, hη, hC, h⟩ := exists_ratio_diameter ν L hD
  refine ⟨η, C, hη, hC, ?_⟩
  intro a ω S E F ha hmesh hs hf
  exact h (ω := ω) ha hmesh (fun i hi j hj => hL (hs i hi) (hs j hj)) hf

/-- Both input conditions may equivalently be checked in the planar
Euclidean coordinates. The sup norm costs at most a factor of two. -/
theorem exists_ratio_distance (ν : CriticalState) (hA : Bornology.IsBounded A) (hD : 0 < D) :
    ∃ η C : ℝ, 0 < η ∧ 1 ≤ C ∧
      ∀ {a : ℝ} {ω : Circle × ℂ} {S E F : Finset PlaneSite}, 0 < a → a ≤ η →
        (∀ i ∈ S, a • Sweep.position ω i ∈ A) →
        (∀ i ∈ S, ∀ j ∈ F, D ≤ dist (a • Sweep.position ω j) (a • Sweep.position ω i)) →
        ∀ x, 1 ≤ C * ratio (planeLaw ν) S E F x ∧ ratio (planeLaw ν) S E F x ≤ C := by
  obtain ⟨η, C, hη, hC, h⟩ := exists_ratio_bound ν hA (half_pos hD)
  refine ⟨η, C, hη, hC, ?_⟩
  intro a ω S E F ha hmesh hs hf
  apply h ha hmesh hs
  intro i hi j hj
  exact (div_le_iff₀' zero_lt_two).mpr ((hf i hi j hj).trans (distance_le_radius ha ω j i))

end UniqueCFT.StripWindow.Likelihood
end
