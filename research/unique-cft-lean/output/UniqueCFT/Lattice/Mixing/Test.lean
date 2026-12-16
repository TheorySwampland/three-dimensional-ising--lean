module

public import UniqueCFT.Lattice.Mixing.Block

/-! Local spin tests and exact summation over a two-block marginal. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable {V : Type*}

/-- A spin test is determined by its restriction to a finite set. -/
def SpinLocal (S : Finset V) (F : (V → Bool) → ℝ) : Prop :=
  ∀ σ τ, (∀ v ∈ S, σ v = τ v) → F σ = F τ

variable {S T : Finset V} {F H : (V → Bool) → ℝ}

lemma SpinLocal.mono (h : SpinLocal S F) (hST : S ⊆ T) : SpinLocal T F :=
  fun σ τ he => h σ τ fun v hv => he v (hST hv)

lemma SpinLocal.mul (hf : SpinLocal S F) (hg : SpinLocal S H) :
    SpinLocal S (fun σ => F σ * H σ) :=
  fun σ τ he => congrArg₂ (· * ·) (hf σ τ he) (hg σ τ he)

lemma SpinLocal.abs (hf : SpinLocal S F) : SpinLocal S (fun σ => |F σ|) :=
  fun σ τ he => congrArg _ (hf σ τ he)

/-- Canonical extension off the observed block. -/
def extendSpin (S : Finset V) (u : ↥S → Bool) (v : V) : Bool :=
  if hv : v ∈ S then u ⟨v, hv⟩ else false

lemma SpinLocal.factor (h : SpinLocal S F) (σ : V → Bool) :
    F (extendSpin S (fun x : ↥S => σ x.val)) = F σ :=
  h _ _ fun v hv => by simp [extendSpin, hv]

lemma SpinLocal.exists_test (h : SpinLocal S F) :
    ∃ f : (↥S → Bool) → ℝ, F = fun σ => f (fun x : ↥S => σ x.val) :=
  ⟨fun u => F (extendSpin S u), funext fun σ => (h.factor σ).symm⟩

variable [Fintype V] (J : V → V → ℝ) (g : V → ℝ) (S T : Finset V)

/-- Disintegration of a finite spin sum by the two observed restrictions.
The blocks may overlap, with incompatible rows and columns receiving zero. -/
lemma blockWeight_test (K : (↥S → Bool) → (↥T → Bool) → ℝ) :
    (∑ a, ∑ b, blockWeight J g S T a b * K a b) =
      ∑ σ, DSS.mass J g σ * K (fun x : ↥S => σ x.val) (fun y : ↥T => σ y.val) := by
  simp only [blockWeight, Finset.sum_mul]
  conv_lhs =>
    arg 2
    ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single (fun x : ↥S => σ x.val)]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

lemma blockWeight_total :
    (∑ a, ∑ b, blockWeight J g S T a b) = DSS.part J g := by
  simpa only [mul_one, DSS.part] using blockWeight_test J g S T (fun _ _ => 1)

lemma blockWeight_left (f : (↥S → Bool) → ℝ) :
    (∑ a, (∑ b, blockWeight J g S T a b) * f a) =
      ∑ σ, DSS.mass J g σ * f (fun x : ↥S => σ x.val) := by
  simp_rw [Finset.sum_mul]
  exact blockWeight_test J g S T (fun a _ => f a)

lemma blockWeight_right (k : (↥T → Bool) → ℝ) :
    (∑ b, (∑ a, blockWeight J g S T a b) * k b) =
      ∑ σ, DSS.mass J g σ * k (fun y : ↥T => σ y.val) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact blockWeight_test J g S T (fun _ b => k b)

end UniqueCFT.Mixing

end
