module

public import StressTensor.Pointwise.Ray
public import StressTensor.Conservation.Order
import Mathlib.Logic.Equiv.Fin.Basic

/-! Split labels by their side of a gap. No convention about the
ordering of labels, nor about the number of labels on a side, is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Pointwise

open Filter Set QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.OsterwalderSchraderAxiom (timeReflection timeReflectionN)
open scoped Classical Topology

variable {n k m : ℕ} {S : Set (Fin n)}

/-- Reindex a tuple so that the labels in S come last. -/
structure Split (S : Set (Fin n)) where
  l : ℕ
  r : ℕ
  e : Fin (l + r) ≃ Fin n
  lower : ∀ i, e (Fin.castAdd r i) ∉ S
  upper : ∀ i, e (Fin.natAdd l i) ∈ S

def splitAt (S : Set (Fin n)) : Split S where
  l := Fintype.card {i // i ∈ Sᶜ}
  r := Fintype.card {i // i ∈ S}
  e := finSumFinEquiv.symm.trans
    (((Fintype.equivFin {i // i ∈ Sᶜ}).symm.sumCongr
      (Fintype.equivFin {i // i ∈ S}).symm).trans
      ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl S)))
  lower i := by
    simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
      Equiv.sumCongr_apply, Sum.map_inl]
    exact ((Fintype.equivFin {i // i ∈ Sᶜ}).symm i).property
  upper i := by
    simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumCongr_apply, Sum.map_inr]
    exact ((Fintype.equivFin {i // i ∈ S}).symm i).property

theorem reflect_invol (x : Point 2) : timeReflection 2 (timeReflection 2 x) = x := by
  funext i
  by_cases h : i = 0 <;> simp [timeReflection, h]

theorem reflect_invol_tensor (A : Tensor) :
    transform (Matrix.diagonal Reflection.timeSign)
      (transform (Matrix.diagonal Reflection.timeSign) A) = A := by
  rw [TwoPoint.transform_comp]
  have hsign : (Matrix.diagonal Reflection.timeSign : Tensor) *
      Matrix.diagonal Reflection.timeSign = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have h : (fun i => Reflection.timeSign i * Reflection.timeSign i) = fun _ => 1 := by
      funext i
      by_cases hi : i = 0 <;> simp [Reflection.sign_eq, hi]
    rw [h]
    rfl
  rw [hsign, TwoPoint.transform_id]

/-- Increase by t the time coordinate of just the labels on the upper side. -/
def move (S : Set (Fin n)) (x : Config 2 n) (t : ℝ) : Config 2 n :=
  fun i => if i ∈ S then x i + Pi.single 0 t else x i

namespace Split

variable (p : Split S)

def lo (i : Fin p.l) := p.e (Fin.castAdd p.r i)

def hi (i : Fin p.r) := p.e (Fin.natAdd p.l i)

theorem lo_injective : Function.Injective p.lo :=
  p.e.injective.comp (Fin.castAdd_injective _ _)

theorem hi_injective : Function.Injective p.hi :=
  p.e.injective.comp (Fin.natAdd_injective _ _)

def left (a : ℝ) (x : Config 2 n) : Config 2 p.l :=
  fun i => timeReflection 2 (x (p.lo i) - Pi.single 0 a)

def right (b : ℝ) (x : Config 2 n) : Config 2 p.r :=
  fun i => x (p.hi i) - Pi.single 0 b

def leftTensor (A : Fin n → Tensor) : Fin p.l → Tensor :=
  fun i => transform (Matrix.diagonal Reflection.timeSign) (A (p.lo i))

def rightTensor (A : Fin n → Tensor) : Fin p.r → Tensor :=
  A ∘ p.hi

theorem tensor_join (A : Fin n → Tensor) :
    Fin.append (fun i => transform (Matrix.diagonal Reflection.timeSign) (p.leftTensor A i))
      (p.rightTensor A) = A ∘ p.e := by
  funext i
  cases i using Fin.addCases <;>
    simp only [Fin.append_left, Fin.append_right, leftTensor, rightTensor,
      reflect_invol_tensor, Function.comp_apply, lo, hi]

theorem join (a δ t : ℝ) (x : Config 2 n) :
    (fun j => Fin.append (timeReflectionN 2 (p.left a x))
      (fun i => p.right (a+δ) x i + Pi.single 0 (t+δ)) j + Pi.single 0 a) =
      move S x t ∘ p.e := by
  funext j
  cases j using Fin.addCases with
  | left i =>
    simp only [Fin.append_left, timeReflectionN, left, reflect_invol, lo, sub_add_cancel,
      Function.comp_apply, move, p.lower i, ite_false]
  | right i =>
    simp only [Fin.append_right, right, hi, Function.comp_apply, move,
      p.upper i, ite_true, ← add_time]
    abel

theorem left_positive {a : ℝ} {x : Config 2 n} (h : ∀ i ∉ S, x i 0 < a) (i : Fin p.l) :
    0 < p.left a x i 0 := by
  simpa [left, timeReflection] using h (p.lo i) (p.lower i)

theorem right_positive {b : ℝ} {x : Config 2 n} (h : ∀ i ∈ S, b < x i 0) (i : Fin p.r) :
    0 < p.right b x i 0 := by
  simpa [right] using h (p.hi i) (p.upper i)

theorem left_continuous (a : ℝ) : Continuous (p.left a) := by
  refine continuous_pi fun i => continuous_pi fun d => ?_
  by_cases hd : d = 0 <;> simp only [left, timeReflection, hd, ite_true, ite_false] <;> fun_prop

theorem right_continuous (b : ℝ) : Continuous (p.right b) := by
  exact continuous_pi fun i => (continuous_apply (p.hi i)).sub continuous_const

variable {Sx : Set (Fin k)} {Sy : Set (Fin m)} (e : Split Sx) (f : Split Sy)
    {x : Config 2 k} {y : Config 2 m}

theorem separated_left (a : ℝ) (hs : IsSeparated x y) :
    IsSeparated (e.left a x) (f.left a y) := by
  obtain ⟨hx, hy, hxy⟩ := separated_iff.mp hs
  refine separated_iff.mpr ⟨?_, ?_, ?_⟩
  · exact fun _ _ h => e.lo_injective (hx (sub_left_inj.mp (Reflection.mirror_injective h)))
  · exact fun _ _ h => f.lo_injective (hy (sub_left_inj.mp (Reflection.mirror_injective h)))
  · exact fun _ _ h => hxy _ _ (sub_left_inj.mp (Reflection.mirror_injective h))

theorem separated_right (b : ℝ) (hs : IsSeparated x y) :
    IsSeparated (e.right b x) (f.right b y) := by
  obtain ⟨hx, hy, hxy⟩ := separated_iff.mp hs
  exact separated_iff.mpr ⟨fun _ _ h => e.hi_injective (hx (sub_left_inj.mp h)),
    fun _ _ h => f.hi_injective (hy (sub_left_inj.mp h)), fun _ _ h => hxy _ _ (sub_left_inj.mp h)⟩

end Split
end StressTensor.Pointwise
end
