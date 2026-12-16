module

public import UniqueCFT.Analysis.Rigidity.Ward.Generator

/-! Truncating the logarithm at either vanishing power gives
the same generator. This lets the source and target jet lengths
be chosen independently. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E →L[ℝ] E} {m n : ℕ}

theorem generator_extend (τ : ℝ) (hm : (U-1)^m = 0) (h : m ≤ n) :
    generator τ m U = generator τ n U := by
  have hv : (1-U)^m = 0 := by rw [← neg_sub,neg_pow,hm,mul_zero]
  unfold generator logStep primitive
  congr 2
  refine Finset.sum_subset (Finset.range_mono h) fun i _ hi => ?_
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le
    (Nat.le_of_not_gt (mt Finset.mem_range.mpr hi))
  rw [hk,add_assoc,pow_add (1-U),hv,zero_mul,smul_zero]

theorem generator_order (τ : ℝ) (hm : (U-1)^m = 0) (hn : (U-1)^n = 0) :
    generator τ m U = generator τ n U := by
  rcases le_total m n with h|h
  · exact generator_extend τ hm h
  exact (generator_extend τ hn h).symm

end UniqueCFT.Rigidity.Ward
end
