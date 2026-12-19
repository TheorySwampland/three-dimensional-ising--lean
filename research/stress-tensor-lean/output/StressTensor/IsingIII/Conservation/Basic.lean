module

public import StressTensor.IsingIII.Conservation.Definition
public import Mathlib.Data.Matrix.Basic

/-! # Single-site operations and matrix elements -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation

variable {ι : Type} {N : ℕ}

/-- Reverse the spin at one site. -/
def flip [DecidableEq ι] (i : ι) (x : Cfg ι) : Cfg ι :=
  fun j => if j = i then !(x j) else x j

@[simp] theorem flip_self [DecidableEq ι] (i : ι) (x : Cfg ι) :
    flip i x i = !(x i) := by simp [flip]

@[simp] theorem flip_other [DecidableEq ι] {i j : ι} (hne : j ≠ i) (x : Cfg ι) :
    flip i x j = x j := ite_eq_right hne

@[simp] theorem flip_flip [DecidableEq ι] (i : ι) (x : Cfg ι) :
    flip i (flip i x) = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

theorem flip_comm [DecidableEq ι] (i j : ι) (x : Cfg ι) :
    flip i (flip j x) = flip j (flip i x) := by
  funext k
  simp only [flip]
  split <;> split <;> rfl

def DiagAt (i : ι) (A : Op ι) : Prop :=
  ∀ x y, x i ≠ y i → A x y = 0

def Quiet [DecidableEq ι] (i : ι) (A : Op ι) : Prop :=
  DiagAt i A ∧ ∀ x y, A (flip i x) (flip i y) = A x y

def X [DecidableEq ι] [Fintype ι] (i : ι) : Op ι :=
  Matrix.of fun x y => if flip i x = y then 1 else 0

def Z [DecidableEq ι] [Fintype ι] (i : ι) : Op ι :=
  Matrix.diagonal fun x => (spin (x i) : ℂ)

def br [DecidableEq ι] [Fintype ι] (A C : Op ι) : Op ι :=
  A * C - C * A

def rotate [DecidableEq ι] [Fintype ι] (h : ℝ) (A : Op ι) : Op ι :=
  B h * A * B (-h)

def tilt [DecidableEq ι] [Fintype ι] (h : ℝ) (i : ι) : Op ι :=
  rotate h (Z i)

/-- The positive multiplier in diagonal conjugation, evaluated at a pair
of configurations. -/
def ratio [NeZero N] (β : ℝ) (x y : Cfg (Site N)) : ℂ :=
  (Real.exp (β * (energy x - energy y)) : ℂ)

end StressTensor.IsingIII.Conservation
