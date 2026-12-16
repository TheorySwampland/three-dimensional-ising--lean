module

public import UniqueCFT.Lattice.Report.Arc.Separation.Position
public import UniqueCFT.Lattice.Report.Arc.Taper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common index for arbitrary inserted sites and translated
external marks in a polynomial window. A third of the separation
scale leaves a strict gap between the two lattice neighborhoods. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Separation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

structure Sample (J : Type*) (M : ℝ) (A : ℕ) where
  H : ℝ
  R : ℝ
  u : Site
  v : J → Site
  large : 1 ≤ H
  wide : 1 ≤ R
  small : R ≤ M * H^A
  inside : (latticeRadius u : ℝ) ≤ M * H^A
  marked : ∀ j, (latticeRadius (v j) : ℝ) ≤ M * H^A
  dist : ∀ j, R ≤ (latticeRadius (v j - u) : ℝ)

namespace Sample

def scale (J : Type*) (M : ℝ) (A : ℕ) : Scale (Sample J M A) := ⟨H,R,large,wide⟩

variable {J : Type*} {M : ℝ} {A : ℕ}

def width (i : Sample J M A) : ℕ := ⌊i.R/3⌋₊

theorem width_le (i : Sample J M A) : (i.width : ℝ) ≤ i.R/3 :=
  Nat.floor_le (div_nonneg (zero_le_one.trans i.wide) (by norm_num))

theorem apart (i : Sample J M A) (j : J) :
    i.width + i.width < latticeRadius (i.v j - i.u) := by
  have h₁ := i.width_le
  have h₂ := i.dist j
  have h₃ : (i.width:ℝ) + i.width < (latticeRadius (i.v j-i.u):ℝ) := by
    linarith only [h₁,h₂,i.wide]
  exact_mod_cast h₃

variable (J M A)

theorem near_width : near (scale J M A) width := by
  refine ⟨3,by norm_num,fun i => ?_⟩
  have he : i.R/3 < (i.width:ℝ)+1 := Nat.lt_floor_add_one _
  change i.R ≤ _
  linarith only [he]

theorem short_width : Short (scale J M A) width := by
  refine Scale.coarse_iff.mpr ⟨A,|M|,abs_nonneg _,fun i => ?_⟩
  rw [Nat.abs_cast]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_abs_self M)
    (pow_nonneg (zero_le_one.trans i.large) A))
  linarith only [i.width_le,i.small,i.wide]

theorem short_u : Short (scale J M A) (fun i => latticeRadius i.u) := by
  refine Scale.coarse_iff.mpr ⟨A,|M|,abs_nonneg _,fun i => ?_⟩
  rw [Nat.abs_cast]
  exact i.inside.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
    (pow_nonneg (zero_le_one.trans i.large) A))

theorem short_v (j : J) : Short (scale J M A) (fun i => latticeRadius (i.v j)) := by
  refine Scale.coarse_iff.mpr ⟨A,|M|,abs_nonneg _,fun i => ?_⟩
  rw [Nat.abs_cast]
  exact (i.marked j).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
    (pow_nonneg (zero_le_one.trans i.large) A))

end Sample
end UniqueCFT.Report.Arc.Far
end
