module

public import UniqueCFT.Conformal.Diamond.Sampling

/-! A finite joint graph approximation for modular generators controls
all the components of the translated diamond formula. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Reading

open QFTInfra.Foundation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : ℕ → Reading E} {L R : ℝ}

/-- Only nine centers, with one common radius, are used here. -/
structure Sampled (u : ℕ → Reading E) (L R : ℝ) : Prop where
  formula : ∀ n, (u n).Pullback L
  pos : 0 < R
  large : L < 2*R
  cauchy : ∀ i : Fin 9, CauchySeq (fun n => centered (u n).K R (-(sample i)))

namespace Sampled

private theorem cauchy_smul {x : ℕ → E} (a : ℝ) (hx : CauchySeq x) :
    CauchySeq (fun n => a • x n) := by
  obtain ⟨_, ht⟩ := cauchySeq_tendsto_of_complete hx
  exact (ht.const_smul a).cauchySeq

omit [NormedSpace ℝ E] in
private theorem cauchy_sub {x y : ℕ → E} (hx : CauchySeq x) (hy : CauchySeq y) :
    CauchySeq (fun n => x n - y n) := by
  obtain ⟨_, ht⟩ := cauchySeq_tendsto_of_complete hx
  obtain ⟨_, hu⟩ := cauchySeq_tendsto_of_complete hy
  exact (ht.sub hu).cauchySeq

variable (h : Sampled u L R)
include h

omit [CompleteSpace E] in
theorem center : CauchySeq (fun n => centered (u n).K R 0) := by
  have ht := h.cauchy 0
  rw [show sample 0 = 0 by rfl, neg_zero] at ht
  exact ht

theorem diff (i : Fin 9) : CauchySeq (fun n => (u n).difference R (sample i)) :=
  cauchy_smul R (cauchy_sub h.center (h.cauchy i))

theorem dilation : CauchySeq (fun n => (u n).D) := by
  simp_rw [fun n => (h.formula n).dilation h.pos h.large]
  exact cauchy_smul (1/2) (cauchy_sub (h.diff 1) (h.diff 2))

theorem energy : CauchySeq (fun n => (u n).P time) := by
  simp_rw [fun n => (h.formula n).energy h.pos h.large]
  exact (h.diff 1).add (h.diff 2)

private theorem space_diff (j : Fin 2) :
    CauchySeq (fun n => (u n).difference R (space j)) ∧
    CauchySeq (fun n => (u n).difference R (-(space j))) ∧
    CauchySeq (fun n => (u n).difference R (time + space j)) := by
  fin_cases j
  · exact ⟨h.diff 3, h.diff 4, h.diff 7⟩
  · exact ⟨h.diff 5, h.diff 6, h.diff 8⟩

theorem lorentz (j : Fin 2) : CauchySeq (fun n => (u n).B j) := by
  simp_rw [fun n => (h.formula n).lorentz h.pos h.large j]
  obtain ⟨ha, hb, _⟩ := h.space_diff j
  exact cauchy_smul (1/2) (cauchy_sub ha hb)

theorem spatial (j : Fin 2) : CauchySeq (fun n => (u n).P (space j)) := by
  simp_rw [fun n => (h.formula n).spatial h.pos h.large j]
  obtain ⟨ha, _, hb⟩ := h.space_diff j
  exact cauchy_sub (cauchy_sub hb (h.diff 1)) ha

theorem translation (v : Point 2) : CauchySeq (fun n => (u n).P v) := by
  rw [point_decomposition v]
  simp only [map_add, map_smul]
  exact ((cauchy_smul _ h.energy).add (cauchy_smul _ (h.spatial 0))).add
    (cauchy_smul _ (h.spatial 1))

theorem origin : CauchySeq (fun n => (u n).origin R) :=
  cauchy_sub (cauchy_smul (R^2/2) h.energy) (cauchy_smul R h.center)

end Sampled
end UniqueCFT.Diamond.Reading
end
