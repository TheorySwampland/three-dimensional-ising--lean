module

public import UniqueCFT.Conformal.Diamond.RealTime
public import UniqueCFT.Conformal.Diamond.WordDynamics

/-! Transfer from one vacuum derivative per test to the real-time Ward
identity of every order. The field word is fixed before choosing a
sufficiently large diamond for its supports. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {n : ℕ}

/-- A vacuum realization of one finite word of field tests. A is the
original field, T its time derivative and B its conformal variation.
Only the matrix element at the varied slot is required. -/
structure FieldWord (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (W : NPointFamily 2) (f g : Fin n → RealTest) where
  Ω : E
  A : Fin n → E → E
  T : Fin n → E → E
  B : Fin n → E → E
  word : Word Ω A
  realizes : ∀ i (h : Test 2 n),
    (∀ x, h x = ∏ j, ((Function.update f i (g i)) j (x j) : ℂ)) →
      W n h = word.insertion B i

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {W : NPointFamily 2} {f g : Fin n → RealTest} {Δ : ℝ}

/-- Testwise vacuum differentiation in all sufficiently large diamonds. -/
def FieldWord.VacuumDerivative (w : FieldWord E W f g) : Prop :=
  ∀ᶠ R : ℝ in atTop, ∃ (M : ModularAction E) (H : E → E) (D : Set E),
    WordDomain w.word (radiusVariation w.T w.B R) M H D ∧
      ∀ i, HasDerivAt (fun t => M.V t (w.A i w.Ω))
        (radiusVariation w.T w.B R i w.Ω) 0

theorem FieldWord.sum_zero (w : FieldWord E W f g) (hv : w.VacuumDerivative)
    (h : Fin n → Test 2 n)
    (hh : ∀ i x, h i x = ∏ j, ((Function.update f i (g i)) j (x j) : ℂ)) :
    ∑ i, W n (h i) = 0 := by
  have he (i : Fin n) := w.realizes i (h i) (hh i)
  simp_rw [he]
  apply Word.special_sum (T := w.T)
  filter_upwards [hv] with R hr
  obtain ⟨_, _, _, hd, hh'⟩ := hr
  exact hd.sum_zero hh'

/-- Only local field products, their graph approximations and a vacuum
derivative are needed. All radii disappear before analytic continuation. -/
theorem realTimeWard_of_vacuum (h : ∀ (n : ℕ) (f : Fin n → RealTest),
    (∀ i, HasCompactSupport (f i : Point 2 → ℝ)) →
    ∀ g : Fin n → RealTest, (∀ i x, g i x = realTimeVariation Δ (f i) x) →
    ∃ w : FieldWord E W f g, w.VacuumDerivative) : RealTimeWard Δ W := by
  intro n f hf g hg
  obtain ⟨w, hw⟩ := h n f hf g hg
  exact w.sum_zero hw

end UniqueCFT.Diamond
end
