module

public import UniqueCFT.Geometry.Sector.Level.Descent

/-! The bounded angular valuation, with no auxiliary measure or
regularity in the angular location of a cut. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Level

open Filter Set
open scoped Topology

variable {H : (ℝ → ℝ) → ℝ} {a b c d z : ℝ} {F G : ℝ → ℝ} {A B : Set ℝ}

theorem common_band (hf : F ∈ bounded) (hg : G ∈ bounded) :
    ∃ c d, 0 < c ∧ Band c d F ∧ Band c d G := by
  obtain ⟨hf,a,b,ha,hF⟩ := hf
  obtain ⟨hg,c,d,hc,hG⟩ := hg
  exact ⟨min a c, max b d, lt_min ha hc,
    ⟨hf.upperSemicontinuous,fun x => ⟨(min_le_left _ _).trans (hF x).1,
      (hF x).2.trans (le_max_left ..)⟩⟩,
    ⟨hg.upperSemicontinuous,fun x => ⟨(min_le_right _ _).trans (hG x).1,
      (hG x).2.trans (le_max_right ..)⟩⟩⟩

theorem Laws.value (h : Laws H) : Cone.ProfileValue bounded H where
  mono _ hf _ hg he := by
    obtain ⟨_,_,hc,hf,hg⟩ := common_band hf hg
    exact h.mono hc hf hg he
  sup _ _ hf hg := by
    obtain ⟨c,d,hc,hF,hG⟩ := common_band hf hg
    exact ⟨hf.1.max hg.1,c,d,hc,(hF.sup hG).bounds⟩
  inf _ _ hf hg := by
    obtain ⟨c,d,hc,hF,hG⟩ := common_band hf hg
    exact ⟨hf.1.min hg.1,c,d,hc,(hF.inf hG).bounds⟩
  split _ _ hf hg := by
    obtain ⟨_,_,hc,hF,hG⟩ := common_band hf hg
    exact h.valuation hc hF hG

end UniqueCFT.Geometry.Sector.Level
end
