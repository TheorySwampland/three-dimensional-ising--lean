module

public import UniqueCFT.Lattice.Report.Lift.Derivative

/-! Row normalization and simultaneous spin reversal are exact
identities along the finite variation. Their derivatives give the
two linear constraints on the response. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open QFTModel.Ising3D Response.Block
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {i : P.menu.I} {K : Kernel P.menu.A} (L : Direction P i)
    (n : ℕ) (hn : 0 < n) (Δ α β : ℝ) (b : P.menu.A) (X : TemperedField)

theorem fineShift_neg (j : Index n) : fineShift n hn Δ j (-X) = -fineShift n hn Δ j X := by
  have he : fine n hn Δ (-X) = -fine n hn Δ X := by
    ext f
    simp [fine]
  rw [fineShift,fineShift,he,map_neg]

theorem variation_flip (hk : Parity K P.menu.flip) :
    variation K L n hn Δ α β (P.menu.flip b) (-X) = variation K L n hn Δ α β b X := by
  let e : Equiv.Perm (Table n P.menu.A) := Function.Involutive.toPerm
    (fun x => P.menu.flip ∘ x) (fun x => funext fun j => P.menu.involutive (x j))
  funext z
  unfold variation
  symm
  refine Fintype.sum_equiv e _ _ fun x => congrArg₂ (· * ·) ?_ ?_
  · refine Finset.prod_congr rfl fun j _ => ?_
    change (K (fineShift n hn Δ j X)).mass (x j) + z * L.val (x j) (fineShift n hn Δ j X) =
      (K (fineShift n hn Δ j (-X))).mass (P.menu.flip (x j)) +
        z * L.val (P.menu.flip (x j)) (fineShift n hn Δ j (-X))
    rw [fineShift_neg,hk,L.flip]
  exact ((P.menu.rule i).block_flip n (α+z*β) P.menu.mark P.menu.odd x b).symm

theorem response_flip (hk : Parity K P.menu.flip) :
    response K L n hn Δ α β (P.menu.flip b) (-X) = response K L n hn Δ α β b X :=
  congrArg (fun F : ℝ → ℝ => deriv F 0) (variation_flip L n hn Δ α β b X hk)

variable (K)

theorem variation_total (z : ℝ) :
    ∑ b, variation K L n hn Δ α β b X z = 1 := by
  let R (j : Index n) (b : P.menu.A) :=
    (K (fineShift n hn Δ j X)).mass b + z * L.val b (fineShift n hn Δ j X)
  have hr (j : Index n) : ∑ b, R j b = 1 := by
    unfold R
    rw [Finset.sum_add_distrib,← Finset.mul_sum,L.zero,mul_zero,add_zero,Law.total]
  unfold variation
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,Law.total,mul_one]
  change (∑ x : Table n P.menu.A, ∏ j, R j (x j)) = _
  rw [← Fintype.prod_sum R]
  simp only [hr,Finset.prod_const_one]

theorem response_total :
    ∑ b, response K L n hn Δ α β b X = 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ => variation_deriv K L n hn Δ α β b X)
  simp_rw [variation_total K L n hn Δ α β X] at h
  exact h.unique (hasDerivAt_const _ _)

end UniqueCFT.Report.Lift
end
