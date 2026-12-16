module

public import UniqueCFT.Conformal.Modular.Limit.Matrix
public import UniqueCFT.Analysis.Modular.Limit.Core

/-!
# Finite modular actions converge on tested vectors

The subalgebras can move nonmonotonically. They need not act cyclically
on the Hilbert space. All estimates come from matrix blocks in the
original concrete representation.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Spectrum

open UniqueCFT.Modular Filter
open scoped Topology

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} [Fintype ι] (R : Spectrum M ι) (Ω : H) (A : H →L[ℂ] H)

def block (i j : ι) := (R.ray i).p * A * (R.ray j).p

theorem block_left (i j : ι) : (R.ray i).p * R.block A i j = R.block A i j := by
  simp only [block, ← mul_assoc, Ray.idem]

theorem block_right (i j : ι) : R.block A i j * (R.ray j).p = R.block A i j := by
  simp only [block, mul_assoc, Ray.idem]

theorem sum_block : ∑ i, ∑ j, R.block A i j = A := by
  simp only [block, ← Finset.mul_sum, ← Finset.sum_mul, R.total, mul_one, one_mul]

def cutoff (n : ℕ) : H →L[ℂ] H :=
  ∑ i, ∑ j, (middle n (R.fraction Ω i j) : ℂ) • R.block A i j

variable {R Ω A}

theorem block_mem (hA : A ∈ M) (i j : ι) : R.block A i j ∈ M :=
  mul_mem (mul_mem (R.ray i).mem hA) (R.ray j).mem

theorem cutoff_mem (hA : A ∈ M) (n : ℕ) : R.cutoff Ω A n ∈ M :=
  sum_mem fun _ _ => sum_mem fun _ _ =>
    M.toStarSubalgebra.smul_mem (block_mem hA _ _) _

theorem Diagonal.cutoff_apply (h : R.Diagonal Ω) (hA : A ∈ M) (n : ℕ) :
    window (localSpace M Ω) n (A Ω) = R.cutoff Ω A n Ω := by
  conv_lhs => rw [← R.sum_block A]
  simp only [sum_apply, map_sum, cutoff, smul_apply, Complex.coe_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact window_eigen (h.compression_block (block_mem hA i j)
    (R.block_left A i j) (R.block_right A i j)) n

theorem Diagonal.clipped_apply (h : R.Diagonal Ω) (hA : A ∈ M) (n : ℕ) (s : ℝ) :
    clipped (localSpace M Ω) n (-s) (window (localSpace M Ω) n (A Ω)) =
      R.action Ω s (R.cutoff Ω A n) Ω := by
  conv_lhs => rw [← R.sum_block A]
  simp only [cutoff, action, Finset.mul_sum, Finset.sum_mul, sum_apply, map_sum,
    smul_mul_assoc, mul_smul_comm, smul_apply, Complex.coe_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact h.window_block (block_mem hA i j) (R.block_left A i j) (R.block_right A i j) n s

theorem Diagonal.windows (h : R.Diagonal Ω) (hA : A ∈ M) (s : ℝ) :
    OnWindows (localSpace M Ω) (-s) (A Ω) (R.action Ω s A Ω) := by
  intro n
  rw [h.clipped_apply hA, h.dist_action s hA (cutoff_mem hA n), h.cutoff_apply hA]

/-- On a fixed limiting standard algebra, strong-star approximation of
self-adjoint vacuum vectors suffices on the approximating side. -/
theorem action_limit {α : Type*} {l : Filter α} {N : α → VonNeumannAlgebra H}
    {κ : α → Type*} [∀ i, Fintype (κ i)] {T : ∀ i, Spectrum (N i) (κ i)}
    {B : α → H →L[ℂ] H} {x : H}
    (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (hin : ∀ i, N i ≤ M)
    (hD : ∀ i, (T i).Diagonal Ω)
    (hi : localSpace M Ω ≤ innerLimit (fun i => localSpace (N i) Ω) l)
    (hB : ∀ i, B i ∈ N i) (hx : Tendsto (fun i => B i Ω) l (𝓝 x)) (s : ℝ) :
    Tendsto (fun i => (T i).action Ω s (B i) Ω) l (𝓝 (motion (standard h h') (-s) x)) := by
  have hk : (localSpace M Ω).symplComp ≤
      innerLimit (fun i => (localSpace (N i) Ω).symplComp) l := by
    intro y hy
    apply innerLimit_of_eventually
    apply Eventually.of_forall
    intro i
    apply ClosedSubmodule.mem_symplComp_iff.mpr
    intro z hz
    exact ClosedSubmodule.mem_symplComp_iff.mp hy _ (localSpace_mono (hin i) Ω hz)
  exact onWindows_limit (compression_limit (S := standard h h') hi hk) hx
    (Eventually.of_forall fun i => (hD i).windows (hB i) s)

end UniqueCFT.Entropy.PulseWord.Algebra.Spectrum
end
