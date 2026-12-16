module

public import UniqueCFT.Analysis.Rigidity.Ward.Nearby

/-! A short-distance estimate written using an inserted kernel is
unchanged when that kernel is replaced by its equal value on the
separated locus. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile (Config separation extend place)
open Profile.Short (insertAt radius_insert full_covered)

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup V] {S : Set (Config ι)} {i : ι}
    {K K' : Config (Option ι) → V} {F : Config ι → Position → V}

theorem near_bound_congr (hS : IsCompact S) (hδ : S ⊆ (separation ι).region)
    (he : ∀ y ∈ (separation (Option ι)).region, K y = K' y)
    (hb : ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ x ∈ S, ∀ z : Position, 0 < ‖z‖ → ‖z‖ < ε →
      ‖K (extend x (place x i + z)) - F x z‖ ≤ C) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ x ∈ S, ∀ z : Position, 0 < ‖z‖ → ‖z‖ < ε →
      ‖K' (extend x (place x i + z)) - F x z‖ ≤ C := by
  obtain ⟨r,C,hr,hC,h⟩ := hb
  obtain ⟨ρ,_,hρ,_,hw⟩ := full_covered i hS hδ
  refine ⟨min r ρ,C,lt_min hr hρ,hC,fun x hx z hz hz' => ?_⟩
  obtain ⟨hr',hρ'⟩ := lt_min_iff.mp hz'
  have hd : dist (Profile.drop (insertAt i x z)) x ≤ ρ := by
    change dist x x ≤ ρ
    rw [dist_self]
    exact hρ.le
  have hm := (hw x hx _ hd ((radius_insert i x z).trans_le hρ'.le)).2
  rw [←he (extend x (place x i + z)) ((hz.trans_eq (radius_insert i x z).symm).trans_le hm)]
  exact h x hx z hz hr'

end UniqueCFT.Rigidity.Ward
end
