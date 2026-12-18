module

public import StressTensor.Ward.Multilinear
public import StressTensor.Ward.Separation
import Mathlib.Tactic.Ring

/-! A lone near leg is orthogonal to the detector vectors of all
exterior legs. It factors out of the Wick recursion even when it is
not the first label peeled by that recursion. The remaining polynomial
may use a different peeling order. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq ι]
    {q : ι → E} {J : Finset ι} {k : ι}

def Reads (q : ι → E) (J : Finset ι) (F : E → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ J, ⟪q i,x⟫ = ⟪q i,y⟫) → F x = F y

theorem polynomial_reads (q : ι → E) (J : Finset ι) : Reads q J (polynomial q J) := by
  intro x y h
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with hJ | hJ
    · subst J
      simp only [polynomial_empty]
    have hs := Finset.erase_ssubset hJ.choose_spec
    have he (S : Finset ι) (hS : S ⊂ J) := ih S hS (fun i hi => h i (hS.1 hi))
    simp only [polynomial_step q hJ, h _ hJ.choose_spec, he _ hs]
    refine congrArg (_ - ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [he _ (Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset j _) hs)]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

structure Peeled (q : ι → E) (k : ι) (J : Finset ι) (F : E → ℝ) : Prop where
  wick : Wick q (J.erase k) F
  reads : Reads q (J.erase k) F
  factor : k ∈ J → ∀ y, polynomial q J y = ⟪q k,y⟫ * F y

theorem peel (ho : ∀ i, i ≠ k → ⟪q i,q k⟫ = 0) (J : Finset ι) :
    ∃ F, Peeled q k J F := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases hk : k ∈ J
    case neg =>
      exact ⟨polynomial q (J.erase k), polynomial_wick _ _, polynomial_reads _ _,
        fun h => False.elim (hk h)⟩
    have h : J.Nonempty := ⟨k,hk⟩
    let i := h.choose
    let S := J.erase i
    have hi : i ∈ J := h.choose_spec
    have hs : S ⊂ J := Finset.erase_ssubset hi
    by_cases e : i = k
    · subst k
      refine ⟨polynomial q S, polynomial_wick _ _, polynomial_reads _ _,fun _ y => ?_⟩
      have he : ∀ j ∈ S, ⟪q j,q i⟫ * polynomial q (S.erase j) y = 0 := by
        intro j hj
        rw [ho j (Finset.mem_erase.mp hj).1,zero_mul]
      rw [polynomial_step q h]
      change ⟪q i,y⟫ * polynomial q S y -
        (∑ j ∈ S, ⟪q j,q i⟫ * polynomial q (S.erase j) y) = _
      rw [Finset.sum_eq_zero he, sub_zero]
    have hk' : k ∈ S := Finset.mem_erase.mpr ⟨Ne.symm e,hk⟩
    have hi' : i ∈ J.erase k := Finset.mem_erase.mpr ⟨e,hi⟩
    obtain ⟨P,hP⟩ := ih S hs
    choose G hG using fun j => ih (S.erase j)
      (Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset j _) hs)
    let T := S.erase k
    have ht : T = (J.erase k).erase i := Finset.erase_right_comm
    have hiT : i ∉ T := by rw [ht]; exact Finset.notMem_erase _ _
    have hjT (j : ι) : (S.erase j).erase k = T.erase j := Finset.erase_right_comm
    let F (y : E) := ⟪q i,y⟫ * P y - ∑ j ∈ T, ⟪q j,q i⟫ * G j y
    refine ⟨F,?_,?_,fun _ y => ?_⟩
    · have hw := Wick.insert hiT hP.wick (G := G) (fun j => by
        rw [← hjT]
        exact (hG j).wick)
      rw [show insert i T = J.erase k by rw [ht,Finset.insert_erase hi']] at hw
      exact hw
    · intro x y hh
      have hsub : T ⊆ J.erase k := ht ▸ Finset.erase_subset i (J.erase k)
      have hread := hP.reads x y (fun j hj => hh j (hsub hj))
      simp only [F,hh i hi',hread]
      refine congrArg (_ - ·) (Finset.sum_congr rfl fun j _ => ?_)
      exact congrArg (_ * ·) ((hG j).reads x y (fun l hl =>
        hh l (hsub ((Finset.mem_erase.mp (hjT j ▸ hl : l ∈ T.erase j)).2))))
    have hq : ⟪q k,q i⟫ = 0 := (real_inner_comm _ _).trans (ho i e)
    have h₂ : (∑ j ∈ S, ⟪q j,q i⟫ * polynomial q (S.erase j) y) =
        ⟪q k,y⟫ * ∑ j ∈ T, ⟪q j,q i⟫ * G j y := by
      rw [← Finset.add_sum_erase S _ hk', hq, zero_mul, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk := (Finset.mem_erase.mp hj).1
      rw [(hG j).factor (Finset.mem_erase.mpr ⟨Ne.symm hjk,hk'⟩)]
      ring
    rw [polynomial_step q h]
    change ⟪q i,y⟫ * polynomial q S y - (∑ j ∈ S, ⟪q j,q i⟫ * polynomial q (S.erase j) y) = _
    rw [hP.factor hk', h₂]
    unfold F
    ring

end StressTensor.Ward
end
