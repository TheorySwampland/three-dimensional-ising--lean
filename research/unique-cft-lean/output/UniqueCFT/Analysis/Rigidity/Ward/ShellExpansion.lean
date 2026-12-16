module

public import UniqueCFT.Analysis.Rigidity.Ward.ShellEstimate
public import UniqueCFT.Analysis.Rigidity.Ward.ShellOrder
public import UniqueCFT.Analysis.Rigidity.Profile.Short.Expansion

/-! From the sampled short-distance expansion to an integrated
expansion uniform over a compact set of separated configurations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward.ShellTest

open Set Filter MeasureTheory
open Profile (Config place extend separation Realized radial)
open Profile.Short

variable {ι α V : Type*} {W : α → Type*}
    [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Fintype α]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [∀ a, NormedAddCommGroup (W a)] [∀ a, NormedSpace ℝ (W a)] [∀ a, CompleteSpace (W a)]
    {w : Position → ℝ} {r : ℝ} {S : Set (Config ι)} {i : ι} {b d M : ℕ}
    {K : Config (Option ι) → V} {T : ∀ a, Config ι → W a →L[ℝ] V}
    {G : ∀ a, Position → W a}

theorem expansion (hw : ShellTest w) (hS : IsCompact S) (hδ : S ⊆ (separation ι).region)
    (hk : Realized b (separation (Option ι)) K)
    (ht : ∀ a, Realized b (separation ι) (T a))
    (hg : ∀ a, Realized b (radial (Fin 3)) (G a))
    (hd : 0 < d) (hu : Samples b d M S i (residue i K T G)) (hr : r ∈ Ioo 0 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ x ∈ S,
      ‖(r^n)^3 • (∫ z, w z • K (extend x (place x i + r^n • z))) -
        ∑ a, (r^n)^3 • ∫ z, w z • T a x (G a (r^n • z))‖ ≤ D*(r^n)^(M+3) := by
  obtain ⟨ε,C,hε,hC,hf⟩ := Profile.Short.expansion hS hδ hk ht hg hd hu
  obtain ⟨ρ,_,hρ,_,hp⟩ := full_covered i hS hδ
  have hc : ContinuousOn K (separation (Option ι)).region := by
    obtain ⟨_,_,h,rfl⟩ := hk
    exact h.smooth.continuousOn
  refine hw.estimate (s := Finset.univ) (f := fun x z => K (insertAt i x z))
    (F := fun a x z => T a x (G a z)) hr (lt_min hε hρ) ?_ ?_ hC ?_
  · intro x hx
    have hi : Continuous (insertAt i x) :=
      (Profile.continuous_extend x).comp (continuous_const.add continuous_id')
    apply hc.comp hi.continuousOn
    intro z hz
    have h₁ : dist (Profile.drop (insertAt i x z)) x ≤ ρ := by
      rw [insertAt,Profile.drop_extend,dist_self]; exact hρ.le
    have h₂ : radius i (insertAt i x z) ≤ ρ := by
      rw [radius_insert]; exact hz.2.le.trans (min_le_right _ _)
    have h₃ := (hp x hx _ h₁ h₂).2
    rw [radius_insert] at h₃
    exact hz.1.trans_le h₃
  · intro a _ x _
    have hi : ContinuousOn (G a) (radial (Fin 3)).region := by
      obtain ⟨_,_,h,he⟩ := hg a
      rw [he]
      exact h.smooth.continuousOn
    exact (T a x).continuous.comp_continuousOn
      (hi.mono fun _ hz => norm_pos_iff.mpr hz)
  exact fun x hx z hz hz' => hf x hx z hz (hz'.trans_le (min_le_left _ _))

end UniqueCFT.Rigidity.Ward.ShellTest
end
