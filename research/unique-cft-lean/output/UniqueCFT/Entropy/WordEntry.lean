module

public import UniqueCFT.Entropy.WordLift

/-! Coordinate operations on the finite direct sum, including multiplication
and adjoint of block matrices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Amplification

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem inner_put_left (i : ι) (x : H) (y : Space ι H) :
    inner ℂ (put i x) y = inner ℂ x (y i) := by
  rw [PiLp.inner_apply]
  rw [Finset.sum_eq_single i]
  · simp [put_apply]
  · intro j _ hj; simp [put_apply, hj]
  · simp

theorem inner_put_right (i : ι) (x : Space ι H) (y : H) :
    inner ℂ x (put i y) = inner ℂ (x i) y := by
  rw [PiLp.inner_apply]
  simp [put_apply, apply_ite]

omit [Fintype ι] in
theorem entry_apply (V : Space ι H →L[ℂ] Space ι H) (i j : ι) (x : H) :
    entry V i j x = V (put j x) i := rfl

theorem entry_sum {κ : Type*} (s : Finset κ) (V : κ → Space ι H →L[ℂ] Space ι H) (i j : ι) :
    entry (∑ k ∈ s, V k) i j = ∑ k ∈ s, entry (V k) i j := by
  apply ContinuousLinearMap.ext
  intro x
  rw [entry_apply, sum_apply, sum_apply]
  exact map_sum (PiLp.proj 2 (𝕜 := ℂ) (fun _ : ι => H) i) _ _

theorem entry_mul (V W : Space ι H →L[ℂ] Space ι H) (i j : ι) :
    entry (V * W) i j = ∑ k, entry V i k * entry W k j := by
  apply ContinuousLinearMap.ext
  intro x
  rw [entry_apply, mul_apply_eq_comp, decompose (W (put j x)), map_sum, sum_apply]
  exact map_sum (PiLp.proj 2 (𝕜 := ℂ) (fun _ : ι => H) i) _ _

theorem entry_star [CompleteSpace H] (V : Space ι H →L[ℂ] Space ι H) (i j : ι) :
    entry (star V) i j = star (entry V j i) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [entry_apply, ← inner_put_right, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left, inner_put_left,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rfl

omit [Fintype ι] in
theorem matrixUnit_entry (a b i j : ι) :
    entry (matrixUnit a b : Space ι H →L[ℂ] Space ι H) i j =
      if i = a ∧ j = b then 1 else 0 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [entry_apply, matrixUnit_apply, put_apply, put_apply]
  simp only [eq_comm (a := b) (b := j)]
  by_cases hi : i = a <;> by_cases hj : j = b <;> simp [hi, hj]

def blocks (T : ι → ι → H →L[ℂ] H) : Space ι H →L[ℂ] Space ι H :=
  ∑ i, ∑ j, diag ι (T i j) * matrixUnit i j

theorem entry_blocks (T : ι → ι → H →L[ℂ] H) (i j : ι) :
    entry (blocks T) i j = T i j := by
  simp only [blocks, entry_sum, left, matrixUnit_entry]
  simp [ite_and, mul_ite]

theorem blocks_entry (V : Space ι H →L[ℂ] Space ι H) :
    blocks (entry V) = V := entry_ext fun i j => entry_blocks _ i j

theorem blocks_apply (T : ι → ι → H →L[ℂ] H) (x : Space ι H) (i : ι) :
    blocks T x i = ∑ j, T i j (x j) := by
  conv_lhs => rw [decompose x, map_sum]
  have h := map_sum (PiLp.proj 2 (𝕜 := ℂ) (fun _ : ι => H) i)
    (fun j => blocks T (put j (x j))) Finset.univ
  refine h.trans ?_
  exact Finset.sum_congr rfl fun j _ => DFunLike.congr_fun (entry_blocks T i j) (x j)

end UniqueCFT.Entropy.PulseWord.Algebra.Amplification
end
