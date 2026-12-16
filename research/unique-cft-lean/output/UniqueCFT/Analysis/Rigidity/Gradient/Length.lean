module

public import UniqueCFT.Analysis.Rigidity.Arc.Length
public import UniqueCFT.Analysis.Rigidity.Arc.FiniteNormalization

/-! A common denominator controls the lengths of finite spans in an
overring modulo a scalar. A uniform finite bound on these lengths
bounds the length of the whole module, for any residue field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Gradient

open Module
open scoped ENat

variable {A : Type} [CommRing A]

theorem length_of_finite_spans (M : Type) [AddCommGroup M] [Module A M]
    {n : ℕ∞} (hn : n ≠ ⊤)
    (h : ∀ s : Finset M, Module.length A (Submodule.span A (s : Set M)) ≤ n) :
    Module.length A M ≤ n := by
  classical
  by_contra hn'
  have ha (s : Finset M) : Submodule.span A (s : Set M) ≠ ⊤ := by
    intro he
    have hs := h s
    rw [he,Module.length_top] at hs
    exact hn' hs
  have hgt (k : ℕ) : ∃ s : Finset M, (k : ℕ∞) ≤ Order.height (Submodule.span A (s : Set M)) := by
    induction k with
    | zero => exact ⟨∅,by simp⟩
    | succ k ih =>
      obtain ⟨s,hs⟩ := ih
      obtain ⟨y,hy⟩ : ∃ y, y ∉ Submodule.span A (s : Set M) := by
        by_contra! h
        exact ha s (top_le_iff.mp (fun y _ => h y))
      have he : Submodule.span A (s : Set M) < Submodule.span A (↑(insert y s) : Set M) := by
        refine lt_of_le_not_ge (Submodule.span_mono (by simp)) ?_
        exact fun hh => hy (hh (Submodule.subset_span (by simp)))
      refine ⟨insert y s,?_⟩
      rw [Nat.cast_succ]
      exact (add_le_add_left hs 1).trans (Order.height_add_one_le he)
  obtain ⟨s,hs⟩ := hgt (n.toNat+1)
  rw [← Module.length_submodule,Nat.cast_succ,ENat.natCast_toNat hn] at hs
  exact lt_irrefl _ ((ENat.add_one_le_iff hn).mp (hs.trans (h s)))

variable [IsDomain A] [IsNoetherianRing A] [Ring.DimensionLEOne A]
    {K : Type} [Field K] [Algebra A K] [IsFractionRing A K]

theorem overring_length (B : Subalgebra A K) {a : A} (ha : a ≠ 0) :
    Module.length A (B ⧸ Ideal.span {algebraMap A B a}) ≤ Ring.ord A a := by
  refine length_of_finite_spans _ (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero ha)) ?_
  intro s
  obtain ⟨P,hP,hb⟩ := Arc.capture_finite B ha (fun x : ↥s => x.val)
  have hs : Submodule.span A (s : Set (B ⧸ Ideal.span {algebraMap A B a})) ≤ P :=
    Submodule.span_le.mpr (fun x hx => hP ⟨x,hx⟩)
  exact (Module.length_le_of_injective (Submodule.inclusion hs)
    (Submodule.inclusion_injective _)).trans hb

theorem overring_noetherian (B : Subalgebra A K) {a : A} (ha : a ≠ 0) :
    IsNoetherian A (B ⧸ Ideal.span {algebraMap A B a}) := by
  have hf := ne_top_of_le_ne_top (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero ha))
    (overring_length B ha)
  rw [Module.length_ne_top_iff,isFiniteLength_iff_isNoetherian_isArtinian] at hf
  exact hf.1

theorem finite_normalization (B : Subalgebra A K) [Algebra.IsIntegral A B] :
    IsNoetherianRing B := by
  refine (isNoetherianRing_iff_ideal_fg B).mpr fun I => ?_
  by_cases hi : I = ⊥
  · rw [hi]
    exact Submodule.fg_bot
  obtain ⟨a,ha,hn⟩ := (I.under A).ne_bot_iff.mp (Ideal.IsIntegral.under_ne_bot A hi)
  let J := Ideal.span ({algebraMap A B a} : Set B)
  have hj : J ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr ha
  have he : IsNoetherian B (B ⧸ J) := isNoetherian_of_tower A (overring_noetherian B hn)
  apply Submodule.fg_of_fg_map_of_fg_inf_ker (Submodule.mkQ J)
  · exact he.noetherian _
  rw [Submodule.ker_mkQ,inf_eq_right.mpr hj]
  exact Submodule.fg_span_singleton _

theorem normalization_dedekind (A : Type) [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Ring.DimensionLEOne A]
    (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] :
    IsDedekindDomain (integralClosure A K) := by
  have : IsNoetherianRing (integralClosure A K) := finite_normalization _
  have : IsIntegrallyClosed (integralClosure A K) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension K
  exact { (inferInstance : IsNoetherianRing (integralClosure A K)),
    (inferInstance : Ring.DimensionLEOne (integralClosure A K)),
    (inferInstance : IsIntegrallyClosed (integralClosure A K)) with }

end UniqueCFT.Rigidity.Gradient
end
