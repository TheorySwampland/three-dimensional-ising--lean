module

public import UniqueCFT.Analysis.Rigidity.Ward.Offset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The continuum integral is independent of the volume offset at
fixed macroscopic radius. This removes every strictly higher level
by a finite shift polynomial, even if the integrals themselves grow
without bound as the radius vanishes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Filter
open scoped Topology

variable {W : ℝ → Type*} [∀ e, NormedAddCommGroup (W e)] [∀ e, NormedSpace ℝ (W e)]
    {L : ∀ e, ℕ → W e →L[ℝ] ℝ} {u v : Offset ℝ} {D : Finset ℝ} {b : ℝ}

theorem Discard.exterior (hb : 1 < b) (hD : 3 ∈ D) (hd : ∀ e ∈ D, 3 ≤ e)
    (hL : ∀ e ∈ D, ∃ m, Order (Real.exp ((3-e)*Real.log b)) m (L e))
    (I : ∀ e, ℕ → ℕ → W e)
    (hv : ∀ k j i, L 3 (k+i+j) (I 3 k j) = v k j i)
    (hu : ∀ i j, Tendsto (fun k => u k j i - ∑ e ∈ D, L e (k+i+j) (I e k j))
      atTop (𝓝 0)) : Discard (u-v) := by
  let U : ℝ → Offset ℝ := fun e k j i => L e (k+i+j) (I e k j)
  have hh (e : ℝ) (he : e ∈ D.erase 3) : Discard (U e) := by
    obtain ⟨hne,he⟩ := Finset.mem_erase.mp he
    obtain ⟨m,hm⟩ := hL e he
    have hq : Real.exp ((3-e)*Real.log b) < 1 := Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (sub_neg.mpr ((hd e he).lt_of_ne hne.symm)) (Real.log_pos hb))
    refine Discard.order (m := m) hq.ne (fun k j => ?_)
    have ho := (hm.offset (k+j)).map (ContinuousLinearMap.apply ℝ ℝ (I e k j))
    have hEq : U e k j = (ContinuousLinearMap.apply ℝ ℝ (I e k j)) ∘
        (fun i => L e (k+j+i)) := by
      funext i
      unfold U
      rw [Nat.add_right_comm k i j]
      rfl
    exact hEq.symm ▸ ho
  refine (Discard.sum hh).approx fun j i => (hu i j).congr fun k => ?_
  rw [← Finset.add_sum_erase _ _ hD,hv,←sub_sub]
  simp only [Pi.sub_apply,Finset.sum_apply,U]

end UniqueCFT.Rigidity.Ward
end
