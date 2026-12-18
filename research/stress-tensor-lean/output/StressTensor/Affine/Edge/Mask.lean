module

public import StressTensor.Affine.Edge.Geometry
public import StressTensor.Affine.Exchange.Input

/-! The finite comparison tables really use one or two visibility grids.
Their two-level precision field is constant on the second grid. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Edge

open QFTModel.Ising3D Exchange
open UniqueCFT.Sharp (amplitude amplitude_le)
open UniqueCFT.Overlap (varianceScale)

variable {D : Finset Site} {s t : ℕ} {x y : Site}

theorem visible_mask (P : Finset (Label D s x)) :
    GridMask D s x s x (visible D (label D s x) P) := by
  intro i j he _
  have h : label D s x i = label D s x j := Subtype.ext he
  simp only [visible, Finset.mem_filter, h, Finset.mem_univ]

theorem intersection_mask (P : Finset (Label D s x)) (Q : Finset (Label D t y)) :
    GridMask D s x t y (visible D (label D s x) P ∩ visible D (label D t y) Q) := by
  intro i j hp hq
  rw [Finset.mem_inter, Finset.mem_inter,
    visible_mask P i j hp hp, visible_mask Q i j hq hq]

theorem level_grid (lo hi : ℝ) (Q : Finset (Label D t y)) :
    OnCoarseGrid D t y (level (label D t y) lo hi Q) := by
  intro i hi' j hj he
  have h : label D t y ⟨i,hi'⟩ = label D t y ⟨j,hj⟩ := Subtype.ext he
  simp only [level, dite_eq_left hi', dite_eq_left hj, h]

theorem level_sq {κ : Type} [Fintype κ] [DecidableEq κ] (q : ↥D → κ)
    {lo hi B : ℝ} (hl : lo^2 ≤ B) (hh : hi^2 ≤ B) (Q : Finset κ) (i : Site) :
    level q lo hi Q i ^ 2 ≤ B := by
  unfold level
  split <;> split <;> assumption

theorem strength_sq (ν : CriticalState) (ht : 1 ≤ t) (hs : s ≤ t) (hts : t ≤ 3*s) (i : Site) :
    strength ν s i ^ 2 ≤ 27 / varianceScale ν t := by
  have hs' : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have h := amplitude_le ν hs' (by exact_mod_cast hs : (s:ℝ) ≤ t)
    (by exact_mod_cast hts : (t:ℝ) ≤ 3*s)
  norm_num [strength] at h ⊢
  exact h

theorem precision_sq (ν : CriticalState) (ht : 1 ≤ t) (hs : s ≤ t) (hts : t ≤ 3*s)
    (Q : Finset (Label D t y)) (i : Site) :
    level (label D t y) (low ν s t) (high ν s t) Q i ^ 2 ≤ 27 / varianceScale ν t := by
  have h₁ : amplitude ν s ^ 2 ≤ 27 / varianceScale ν t := strength_sq ν ht hs hts i
  have h₂ : amplitude ν t ^ 2 ≤ 27 / varianceScale ν t :=
    strength_sq ν ht le_rfl (by omega) i
  unfold low high
  rcases le_total (amplitude ν s) (amplitude ν t) with h|h
  · rw [min_eq_left h, max_eq_right h]
    exact level_sq _ h₁ h₂ Q i
  rw [min_eq_right h, max_eq_left h]
  exact level_sq _ h₂ h₁ Q i

end StressTensor.Affine.Edge
end
