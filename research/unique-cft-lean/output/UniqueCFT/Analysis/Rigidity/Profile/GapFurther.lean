module

public import UniqueCFT.Analysis.Rigidity.Profile.GapPower
public import UniqueCFT.Analysis.Rigidity.Profile.PowerStencil
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Once one pure difference has the requested separation bound,
every higher difference in that direction retains it. The polynomial
growth exponent is independent of the difference order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    {δ : Gap ι} {c : ℝ} {f : Grid ι → V}

omit [DecidableEq ι] in
theorem gap_stencil {b : ℕ} (hs : Stable δ c) (hn : ∀ x, 0 ≤ δ.val x) (hb : 2 ≤ b) :
    StencilWeight b (gapWeight δ c) :=
  ⟨gap_one hs hn,fun h => gap_block hs hn h,gap_parent hs hn hb⟩

theorem SeparatedHigh.weighted (h : SeparatedHigh δ f) (hs : Stable δ c)
    (hn : ∀ x, 0 ≤ δ.val x) :
    ∃ Q : ℕ, ∀ d : ℕ, ∀ i : ι, ∃ N : ℕ,
      AtPower (gapWeight δ c) Q d (diff (List.replicate N i) f) := by
  obtain ⟨Q,hQ⟩ := h
  refine ⟨Q,fun d i => ?_⟩
  obtain ⟨N,K,hK,hf⟩ := hQ d i
  have hc := hs.1
  refine ⟨N,(1+2*c)^d*K,by positivity,fun z => ?_⟩
  have hz := pow_le_pow_left₀ (zero_le_one.trans (gap_one hs hn z)) (gap_compare hs hn z) d
  rw [mul_pow] at hz
  refine (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf z) (by positivity)

theorem SeparatedHigh.stage (h : SeparatedHigh δ f) (hs : Stable δ c)
    (hn : ∀ x, 0 ≤ δ.val x) :
    ∃ Q : ℕ, ∀ d : ℕ, ∀ i : ι, ∃ N : ℕ, ∀ n ≥ N, ∃ K : ℝ, 0 ≤ K ∧
      ∀ z, (1+δ.val (realPoint z))^d * ‖diff (List.replicate n i) f z‖ ≤ K*extent z^Q := by
  have hw : StencilWeight 2 (gapWeight δ c) :=
    gap_stencil hs hn le_rfl
  obtain ⟨Q,hQ⟩ := h.weighted hs hn
  refine ⟨Q,fun d i => ?_⟩
  obtain ⟨N,hN⟩ := hQ d i
  refine ⟨N,fun n hn' => ?_⟩
  have he := hN.further hw (List.replicate (n-N) i)
  rw [← diff_append,← List.replicate_add,Nat.sub_add_cancel hn'] at he
  obtain ⟨K,hK,hf⟩ := he
  refine ⟨K,hK,fun z => ?_⟩
  have hu : 1+δ.val (realPoint z) ≤ gapWeight δ c z := by
    unfold gapWeight
    linarith only [hs.1]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (add_nonneg zero_le_one (hn _)) hu _) (norm_nonneg _)).trans (hf z)

end UniqueCFT.Rigidity.Profile
end
