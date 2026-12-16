module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Linarith

/-! A compact convex family with a feasible test for every
nonnegative price vector has a simultaneous feasible member. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Set
open scoped Classical

variable {κ : Type} [Fintype κ] {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] {U : Set X} {f : X → κ → ℝ}

theorem simultaneous_choice (hU : IsCompact U) (hC : Convex ℝ U) (hf : Continuous f)
    (hc : ∀ x ∈ U, ∀ y ∈ U, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
      f (a • x + b • y) ≤ a • f x + b • f y)
    (h : ∀ w : κ → ℝ, (∀ i, 0 ≤ w i) → ∃ x ∈ U, ∑ i, w i * f x i ≤ 0) :
    ∃ x ∈ U, ∀ i, f x i ≤ 0 := by
  let S := {y : κ → ℝ | ∃ x ∈ U, f x ≤ y}
  have hs : Convex ℝ S := by
    rintro z ⟨x,hx,hxz⟩ t ⟨y,hy,hyt⟩ a b ha hb he
    refine ⟨_,hC hx hy ha hb he,(hc x hx y hy a b ha hb he).trans ?_⟩
    intro i
    exact add_le_add (mul_le_mul_of_nonneg_left (hxz i) ha)
      (mul_le_mul_of_nonneg_left (hyt i) hb)
  have hclosed : IsClosed S := by
    let _ := isCompact_iff_compactSpace.mp hU
    let T := {p : (κ → ℝ) × U | ∀ i, f p.2.val i ≤ p.1 i}
    have ht : IsClosed T := by
      simp only [T,Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le
        ((continuous_apply i).comp (hf.comp continuous_snd.subtypeVal))
        ((continuous_apply i).comp continuous_fst)
    have he : S = Prod.fst '' T := by
      ext y
      constructor
      · rintro ⟨x,hx,hy⟩
        exact ⟨(y,⟨x,hx⟩),hy,rfl⟩
      rintro ⟨p,hp,rfl⟩
      exact ⟨p.2,p.2.property,hp⟩
    rw [he]
    exact isClosedMap_fst_of_compactSpace T ht
  suffices (0 : κ → ℝ) ∈ S from this
  by_contra hbad
  obtain ⟨L,t,h₀,hL⟩ := geometric_hahn_banach_point_closed hs hclosed hbad
  rw [map_zero] at h₀
  let e (i : κ) : κ → ℝ := Pi.single i 1
  have hp (x) (hx : x ∈ U) : 0 < L (f x) := h₀.trans (hL _ ⟨x,hx,le_rfl⟩)
  obtain ⟨x,hx,_⟩ := h 0 (fun _ => le_rfl)
  have hn (i : κ) : 0 ≤ L (e i) := by
    by_contra! hi
    let a := L (f x) / (-L (e i))
    have ha : 0 ≤ a := div_nonneg (hp x hx).le (neg_pos.mpr hi).le
    have hu : f x + a • e i ∈ S := by
      refine ⟨x,hx,fun j => le_add_of_nonneg_right (mul_nonneg ha ?_)⟩
      by_cases hj : j = i <;> simp [e,hj]
    have hv := h₀.trans (hL _ hu)
    rw [map_add,map_smul,smul_eq_mul,show a * L (e i) = -L (f x) by
      unfold a
      rw [div_neg,neg_mul,div_mul_cancel₀ _ hi.ne],add_neg_cancel] at hv
    exact lt_irrefl _ hv
  obtain ⟨y,hy,he⟩ := h (fun i => L (e i)) hn
  have hh : ∑ i, f y i • e i = f y := by
    funext i
    simp [Finset.sum_apply,e,Pi.single_apply]
  have hu := hp _ hy
  rw [←hh,map_sum] at hu
  exact (not_le.mpr hu) (by simpa only [map_smul,smul_eq_mul,mul_comm] using he)

end UniqueCFT.Rigidity.Velocity.Circuit
end
