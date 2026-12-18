module

public import StressTensor.Pointwise.Local
public import StressTensor.Pointwise.Direction
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Use a single tuple for the coordinates of the two species. The
time direction can be exchanged with any axis by an orthogonal action. -/

@[expose] public section
noncomputable section
namespace StressTensor.Pointwise

open Filter Set Metric QFTInfra.Foundation QFTModel.Ising3D Matrix
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (configurationSuffixShift configurationSuffixShift_eq_add isOpen_setOf_injective_config)
open scoped Topology

variable {K : MixedKernel} {n k m : ℕ}

/-- Split an ordered tuple into its stress and magnetic slots. -/
def unpack (q : Config 2 (k+m)) : Config 2 k × Config 2 m :=
  (q ∘ Fin.castAdd m, q ∘ Fin.natAdd k)

theorem unpack_append (x : Config 2 k) (y : Config 2 m) :
    unpack (Fin.append x y) = (x, y) := by
  ext i j <;> simp [unpack]

theorem unpack_separated {q : Config 2 (k+m)} (hq : Function.Injective q) :
    IsSeparated (unpack q : Config 2 k × Config 2 m).1 (unpack q).2 := by
  unfold IsSeparated
  suffices Fin.append (q ∘ Fin.castAdd m) (q ∘ Fin.natAdd k) = q from this.symm ▸ hq
  funext i
  cases i using Fin.addCases <;> simp

theorem continuous_unpack :
    Continuous (unpack : Config 2 (k+m) → Config 2 k × Config 2 m) :=
  (continuous_pi fun i => continuous_apply (Fin.castAdd m i)).prodMk
    (continuous_pi fun i => continuous_apply (Fin.natAdd k i))

/-- A fixed scalar entry, with argument in the cut-coordinate chart. -/
def entry (K : MixedKernel) (m : ℕ) (A : Fin k → Tensor) (q : Config 2 (k+m)) :=
  K k m (unpack q).1 (unpack q).2 A

theorem entry_continuous (hc : Primary.Regular K) (A : Fin k → Tensor)
    {q : Config 2 (k+m)} (hq : Function.Injective q) :
    ContinuousAt (entry K m A) q := by
  have hc' := (hc k m A).continuousAt ((open_separated _ _).mem_nhds
    (show unpack q ∈ {p : Config 2 k × Config 2 m | IsSeparated p.1 p.2} from
      unpack_separated hq))
  exact hc'.comp (x := q) continuous_unpack.continuousAt

def acted (Q : Tensor) (q : Config 2 n) : Config 2 n := fun i => Q *ᵥ q i

theorem acted_continuous (Q : Tensor) : Continuous (acted (n := n) Q) := by
  unfold acted
  fun_prop

theorem acted_injective {Q : Tensor} (hQ : Q.transpose * Q = 1)
    {q : Config 2 n} (hq : Function.Injective q) : Function.Injective (acted Q q) := by
  intro i j he
  have ht := congrArg (Q.transpose *ᵥ ·) he
  simp only [acted, mulVec_mulVec, hQ, one_mulVec] at ht
  exact hq ht

theorem entry_acted (he : Rigid K) (A : Fin k → Tensor) {q : Config 2 (k+m)}
    (hq : Function.Injective q) {Q : Tensor} (hQ : Q.transpose * Q = 1) :
    entry K m (fun i => transform Q (A i)) (acted Q q) = entry K m A q := by
  simpa only [entry, unpack, acted, Function.comp_def, add_zero] using
    he k m _ _ (unpack_separated hq) A Q 0 hQ

def turn (d : Fin 3) : Tensor := Equiv.Perm.permMatrix ℝ (Equiv.swap 0 d)

theorem turn_orthogonal (d : Fin 3) : (turn d).transpose * turn d = 1 := by
  rw [turn, transpose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

theorem turned_time (d : Fin 3) (q : Config 2 n) (i : Fin n) : acted (turn d) q i 0 = q i d := by
  simp [acted, turn, permMatrix_mulVec]

theorem turn_shift (d : Fin 3) (q : Config 2 n) (rank : Equiv.Perm (Fin n)) (j : Fin n) (t : ℝ) :
    acted (turn d) (configurationSuffixShift rank d j.val t q) =
      move {i | j ≤ rank i} (acted (turn d) q) t := by
  funext i r
  by_cases h : j ≤ rank i
  · by_cases hr : r = 0
    · simp [acted, turn, permMatrix_mulVec, configurationSuffixShift, move, hr, h, Fin.le_def.mp h]
    have hn : Equiv.swap 0 d r ≠ d := mt (Equiv.swap_apply_eq_iff.mp ·) (by simpa using hr)
    simp [acted, turn, permMatrix_mulVec, configurationSuffixShift, move, h, hn, hr]
  simp [acted, turn, permMatrix_mulVec, configurationSuffixShift, move, h,
    show ¬j.val ≤ (rank i).val from h]

theorem left_move (S : Set (Fin (k+m))) (q : Config 2 (k+m)) (t : ℝ) :
    (unpack (move S q t) : Config 2 k × Config 2 m).1 =
      move {i | Fin.castAdd m i ∈ S} (unpack q).1 t := rfl

theorem right_move (S : Set (Fin (k+m))) (q : Config 2 (k+m)) (t : ℝ) :
    (unpack (move S q t) : Config 2 k × Config 2 m).2 =
      move {i | Fin.natAdd k i ∈ S} (unpack q).2 t := rfl

end StressTensor.Pointwise
end
