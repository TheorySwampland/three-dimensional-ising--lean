module

public import StressTensor.Conservation.Basic
public import StressTensor.Conservation.Packet.Gram

/-! The reflected preimage of a single stress at negative time. It is
represented as a positive-time word, with both tensor indices reflected. -/

@[expose] public section
noncomputable section
namespace StressTensor.Conservation.Packet

open Filter QFTInfra.Foundation
open QFTInfra.OsterwalderSchraderAxiom (timeReflection timeReflectionN)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

def mirror (A : Tensor) : Tensor := transform (Matrix.diagonal Reflection.timeSign) A

theorem mirror_mirror (A : Tensor) : mirror (mirror A) = A := by
  have h : Matrix.diagonal Reflection.timeSign * Matrix.diagonal Reflection.timeSign =
      (1 : Tensor) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, Reflection.sign_eq, Matrix.one_apply_eq]
      split <;> norm_num
    simp [h]
  unfold mirror transform
  rw [Matrix.diagonal_transpose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, one_mul,
    Matrix.mul_assoc, h, Matrix.mul_one]

variable {x : Point 2}

/-- The word which on reflection inserts A at x. -/
def singleton (x : Point 2) (hx : x 0 < 0) (A : Tensor) : PositiveWord where
  k := 1
  m := 0
  x := ![timeReflection 2 x]
  y := Fin.elim0
  polarization := ![mirror A]
  separated := separated_iff.mpr ⟨Function.injective_of_subsingleton _,
    Function.injective_of_subsingleton _, fun _ j => Fin.elim0 j⟩
  stressTime := by intro i; fin_cases i; simpa [timeReflection] using hx
  magneticTime := fun i => Fin.elim0 i

private theorem kernel_cast (K : MixedKernel) {k m k' m' : ℕ} (hk : k' = k) (hm : m' = m)
    (p : Config 2 k) (q : Config 2 m) (A : Fin k → Tensor) :
    K k' m' (p ∘ Fin.cast hk) (q ∘ Fin.cast hm) (A ∘ Fin.cast hk) =
      K k m p q A := by
  subst k' m'
  rfl

theorem singleton_pair (K : MixedKernel) (hx : x 0 < 0) (A : Tensor) (w : PositiveWord) :
    reflectedPairing K (singleton x hx A) w =
      K (w.k + 1) w.m (Fin.cons x w.x) w.y (Fin.cons A w.polarization) := by
  have hr : timeReflection 2 (timeReflection 2 x) = x := by
    funext d
    by_cases hd : d = 0 <;> simp [timeReflection, hd]
  change K (1 + w.k) (0 + w.m) (Fin.append (timeReflectionN 2 ![timeReflection 2 x]) w.x)
    (Fin.append (timeReflectionN 2 (Fin.elim0 : Config 2 0)) w.y)
    (Fin.append (fun i => mirror (![mirror A] i)) w.polarization) = _
  rw [Fin.append_left_eq_cons, Fin.append_left_nil _ _ rfl, Fin.append_left_eq_cons]
  simp only [timeReflectionN, Matrix.cons_val_zero, hr, mirror_mirror]
  exact kernel_cast K (Nat.add_comm 1 w.k) (Nat.zero_add w.m)
    (Fin.cons x w.x) w.y (Fin.cons A w.polarization)

/-- A displacement in the derivative index. -/
def slide (x : Point 2) (d : Fin 3) (t : ℝ) : Point 2 := x + t • Pi.single d 1

@[simp] theorem slide_zero (x : Point 2) (d : Fin 3) : slide x d 0 = x := by simp [slide]

theorem slide_negative (hx : x 0 < 0) (d : Fin 3) :
    ∀ᶠ t in 𝓝 0, slide x d t 0 < 0 := by
  have hc : Continuous (fun t => slide x d t 0) := by unfold slide; fun_prop
  exact (hc.tendsto 0).eventually_lt_const (by simpa using hx)

/-- Away from the negative half-space we use the undisplaced word. This
total extension does not change the germ used for the derivative. -/
def moving (x : Point 2) (hx : x 0 < 0) (b : Fin 3) (t : ℝ) (d : Fin 3) : PositiveWord :=
  if h : slide x d t 0 < 0 then singleton (slide x d t) h (Matrix.single d b 1)
  else singleton x hx (Matrix.single d b 1)

theorem moving_eq (hx : x 0 < 0) (b d : Fin 3) {t : ℝ} (h : slide x d t 0 < 0) :
    moving x hx b t d = singleton (slide x d t) h (Matrix.single d b 1) := by
  rw [moving, dite_eq_left h]

end StressTensor.Conservation.Packet
end
