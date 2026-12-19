module

public import StressTensor.IsingIII.Conservation.Contact.Slice
public import StressTensor.IsingIII.Conservation.Chain.Main

/-! # Matrix insertions tested by products of layer functions -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation.Lattice

abbrev Layer (N : ℕ) := Cfg (Site N) → ℝ
abbrev Test (N : ℕ) := ZMod N → Layer N

variable {N : ℕ} [NeZero N] {β : ℝ}

def factors (g : Test N) (X : Path N) : ℝ := ∏ s, g s (X s)

def layerDiag (f : Layer N) : Op (Site N) :=
  Matrix.diagonal fun x => (f x : ℂ)

def Slice.factor (L : Slice N β) (g : Test N) (t : ZMod N) : Op (Site N) :=
  layerDiag (g t) * L.T.val

/-- A test of a matrix inserted just before the diagonal observation at `t`. -/
def Slice.pair (L : Slice N β) (t : ZMod N) (g : Test N) (A : Op (Site N)) : ℂ :=
  Matrix.trace (A * chain (L.factor g) t N)

def Uses (S : Set (Point N)) (g : Test N) : Prop :=
  ∀ t x y, (∀ p, (t, p) ∈ S → x p = y p) → g t x = g t y

def Distant (a : Site N) (r : ℕ) (f : Layer N) : Prop :=
  ∀ x y, Set.EqOn x y (patch a r)ᶜ → f x = f y

def Avoids (g : Test N) (t : ZMod N) (k : ℕ) (a : Site N) (r : ℕ) : Prop :=
  ∀ j : ℕ, j < k → Distant a r (g (t+j))

@[simp] theorem layerDiag_one : layerDiag (fun _ : Cfg (Site N) => 1) = 1 := by
  simp [layerDiag]

theorem Slice.factor_apply (L : Slice N β) (g : Test N) (t : ZMod N) (x y : Cfg (Site N)) :
    L.factor g t x y = (g t x : ℂ) * L.T.val x y := by
  rw [Slice.factor, layerDiag, Matrix.diagonal_mul]

theorem Slice.pair_one (L : Slice N β) (t : ZMod N) (g : Test N) :
    L.pair t g 1 = (total β (factors g) : ℂ) := by
  rw [Slice.pair, one_mul, trace_chain, total, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro X _
  simp only [L.factor_apply, L.entry, Finset.prod_mul_distrib, factors, pathWeight,
    Complex.ofReal_mul, Complex.ofReal_prod, Finset.mul_sum, Real.exp_sum]

theorem Slice.pair_zero (L : Slice N β) (t : ZMod N) (g : Test N) : L.pair t g 0 = 0 := by
  simp [Slice.pair]

theorem Slice.pair_sum {ι : Type} (L : Slice N β) (t : ZMod N) (g : Test N)
    (s : Finset ι) (A : ι → Op (Site N)) :
    L.pair t g (∑ i ∈ s, A i) = ∑ i ∈ s, L.pair t g (A i) := by
  simp only [Slice.pair, Matrix.sum_mul, Matrix.trace_sum]

theorem Slice.pair_smul (L : Slice N β) (t : ZMod N) (g : Test N) (c : ℂ) (A : Op (Site N)) :
    L.pair t g (c • A) = c * L.pair t g A := by
  rw [Slice.pair, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Slice.pair]

theorem Slice.pair_sub (L : Slice N β) (t : ZMod N) (g : Test N) (A C : Op (Site N)) :
    L.pair t g (A - C) = L.pair t g A - L.pair t g C := by
  rw [Slice.pair, sub_mul, Matrix.trace_sub, Slice.pair, Slice.pair]

theorem Slice.pair_add (L : Slice N β) (t : ZMod N) (g : Test N) (A C : Op (Site N)) :
    L.pair t g (A + C) = L.pair t g A + L.pair t g C := by
  rw [Slice.pair, add_mul, Matrix.trace_add, Slice.pair, Slice.pair]

theorem total_sum {ι : Type} (β : ℝ) (s : Finset ι) (G : ι → Path N → ℝ) :
    total β (fun X => ∑ i ∈ s, G i X) = ∑ i ∈ s, total β (G i) := by
  simp only [total, Finset.sum_mul]
  exact Finset.sum_comm

theorem total_scale (β : ℝ) (c : ℝ) (G : Path N → ℝ) :
    total β (fun X => c * G X) = c * total β G := by
  simp only [total, Finset.mul_sum, mul_assoc]

end StressTensor.IsingIII.Conservation.Lattice
