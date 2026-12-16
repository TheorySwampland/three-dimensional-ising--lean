module

public import UniqueCFT.Geometry.Sector.Corners

/-! # Independent angular halves of a dimensionless disk -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Wedge

def unitRoof : Profile := parabola 1 0 1

def pair (L R : Profile) : Profile := fun y => if y ≤ 0 then L y else R y

theorem unitRoof_fit : Fits 1 1 0 unitRoof := Fits.roof one_pos _ _

theorem unitRoof_trimmed : Trimmed 1 1 0 unitRoof := ⟨1,1,one_pos,fun _ _ => rfl⟩

variable {L R A B C D : Profile}

theorem Fits.paired (hL : Fits 1 1 0 L) (hR : Fits 1 1 0 R) :
    Fits 1 1 0 (pair L R) where
  continuous := continuous_if_le continuous_id' continuous_const
    hL.continuous.continuousOn hR.continuous.continuousOn
    (fun y hy => by rw [hy,hL.center,hR.center])
  lower y := by
    by_cases h : y ≤ 0
    · simpa only [pair, ite_eq_left h] using hL.lower y
    simpa only [pair, ite_eq_right h] using hR.lower y
  upper y := by
    by_cases h : y ≤ 0
    · simpa only [pair, ite_eq_left h] using hL.upper y
    simpa only [pair, ite_eq_right h] using hR.upper y

theorem Trimmed.paired (hL : Trimmed 1 1 0 L) (hR : Trimmed 1 1 0 R) :
    Trimmed 1 1 0 (pair L R) := by
  obtain ⟨d,m,hd,hl⟩ := hL
  obtain ⟨e,n,he,hr⟩ := hR
  refine ⟨min d e,max m n,lt_min hd he,fun y hy => ?_⟩
  rw [pair]
  split
  · exact hl y (hy.imp (fun h => h.trans (min_le_left _ _))
      (fun h => (le_max_left _ _).trans h))
  exact hr y (hy.imp (fun h => h.trans (min_le_right _ _))
    (fun h => (le_max_right _ _).trans h))

theorem pair_same (F : Profile) : pair F F = F := by funext y; simp [pair]

theorem Corners.pairs (h : Corners 1 1 0 A B C D) :
    pair A unitRoof = pair C unitRoof ∧ pair B unitRoof = pair D unitRoof ∧
      pair unitRoof A = pair unitRoof B ∧ pair unitRoof C = pair unitRoof D := by
  constructor
  · funext y
    by_cases hy : y ≤ 0
    · simp [pair,hy,h.left₁ y hy]
    simp [pair,hy]
  constructor
  · funext y
    by_cases hy : y ≤ 0
    · simp [pair,hy,h.left₀ y hy]
    simp [pair,hy]
  constructor
  · funext y
    by_cases hy : y ≤ 0
    · simp [pair,hy]
    simp [pair,hy,h.right₁ y (le_of_not_ge hy)]
  funext y
  by_cases hy : y ≤ 0
  · simp [pair,hy]
  simp [pair,hy,h.right₀ y (le_of_not_ge hy)]

end UniqueCFT.Geometry.Sector
end

