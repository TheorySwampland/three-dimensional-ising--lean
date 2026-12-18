module

public import StressTensor.Ward.Polynomial

/-! Exact multilinearity in the detector vectors, including every
subtracted contraction. A change of the weights can therefore be
estimated with a single small leg in each summand. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq ι]
    {q r u : ι → E} {J : Finset ι}

theorem polynomial_agree (h : ∀ i ∈ J, q i = r i) (y : E) :
    polynomial q J y = polynomial r J y := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with hJ | hJ
    · subst J
      simp only [polynomial_empty]
    have hs := Finset.erase_ssubset hJ.choose_spec
    have he (S : Finset ι) (hS : S ⊂ J) := ih S hS (fun i hi => h i (hS.1 hi))
    simp only [polynomial_step q hJ, polynomial_step r hJ, h _ hJ.choose_spec, he _ hs]
    refine congrArg (_ - ·) (Finset.sum_congr rfl fun j hj => ?_)
    rw [h j (hs.1 hj), he _ (Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset j _) hs)]

theorem polynomial_slot {k : ι} (hk : k ∈ J) (he : ∀ i, i ≠ k → q i = r i)
    (hu : ∀ i, i ≠ k → u i = r i) (hd : u k = q k - r k) (y : E) :
    polynomial q J y - polynomial r J y = polynomial u J y := by
  have hp {S : Finset ι} (hS : k ∉ S) : polynomial q S y = polynomial r S y :=
    polynomial_agree (fun i hi => he i (fun e => hS (e ▸ hi))) y
  have ht {S : Finset ι} (hS : k ∉ S) : polynomial u S y = polynomial r S y :=
    polynomial_agree (fun i hi => hu i (fun e => hS (e ▸ hi))) y
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    have h : J.Nonempty := ⟨k,hk⟩
    let i := h.choose
    let S := J.erase i
    have hs : S ⊂ J := Finset.erase_ssubset h.choose_spec
    have h₁ : ⟪q i,y⟫ * polynomial q S y - ⟪r i,y⟫ * polynomial r S y =
        ⟪u i,y⟫ * polynomial u S y := by
      by_cases e : i = k
      · have ha : k ∉ S := e ▸ Finset.notMem_erase i J
        rw [hp ha, ht ha, e, hd, inner_sub_left, sub_mul]
      · rw [he i e, hu i e, ← mul_sub, ih S hs (Finset.mem_erase.mpr ⟨Ne.symm e,hk⟩)]
    have h₂ (j : ι) (hj : j ∈ S) :
        ⟪q j,q i⟫ * polynomial q (S.erase j) y - ⟪r j,r i⟫ * polynomial r (S.erase j) y =
          ⟪u j,u i⟫ * polynomial u (S.erase j) y := by
      by_cases e : i = k
      · have ha : k ∉ S.erase j := fun hkj =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp hkj).2).1 e.symm
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1.trans_eq e
        rw [hp ha, ht ha, he j hjk, hu j hjk, e, hd, inner_sub_right, sub_mul]
      by_cases e' : j = k
      · subst j
        have ha := Finset.notMem_erase k S
        rw [hp ha, ht ha, he i e, hu i e, hd, inner_sub_left, sub_mul]
      have hj' : k ∈ S.erase j :=
        Finset.mem_erase.mpr ⟨Ne.symm e',Finset.mem_erase.mpr ⟨Ne.symm e,hk⟩⟩
      rw [he i e, hu i e, he j e', hu j e', ← mul_sub,
        ih _ (Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset j _) hs) hj']
    simp only [polynomial_step q h, polynomial_step r h, polynomial_step u h]
    rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib]
    exact congrArg₂ (· - ·) h₁ (Finset.sum_congr rfl h₂)

end StressTensor.Ward
end
