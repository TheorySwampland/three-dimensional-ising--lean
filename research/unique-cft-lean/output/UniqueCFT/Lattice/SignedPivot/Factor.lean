module

public import UniqueCFT.Lattice.Mixing.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A signed determinant estimate in unnormalized coordinates.
The two rare factors are exactly a row sum and a column sum of the
unsigned table, including both orientations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.SignedPivot

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open DSS (sgn)

abbrev Table := Bool → Bool → Bool → ℝ

/-- The first two bits choose the pattern or the uniform positive row
and column. The third bit chooses the orientation of the column. -/
def table {I J : Type*} (p : (I → Bool) → (J → Bool) → ℝ)
    (u : I → Bool) (v : J → Bool) : Table :=
  fun s t r => p (fun i => if u i then true else s)
    (fun j => if v j then r else if r then t else !t)

def signed (A : Table) (s t : Bool) := A s t true - A s t false
def unsigned (A : Table) (s t : Bool) := A s t true + A s t false

def determinant (A : Table) :=
  signed A false false * signed A true true - signed A false true * signed A true false

def rowMass (A : Table) := unsigned A false false + unsigned A false true
def colMass (A : Table) := unsigned A false false + unsigned A true false

def Bound (A : Table) (ε : ℝ) : Prop :=
  |determinant A| ≤ ε * rowMass A * colMass A

variable {A B : Table} {ε k : ℝ}

theorem Bound.divide (h : Bound A ε) (hk : 0 < k)
    (he : ∀ s t r, A s t r = k * B s t r) : Bound B ε := by
  have hs (s t : Bool) : signed A s t = k * signed B s t := by
    rw [signed, he, he, signed, mul_sub]
  have hu (s t : Bool) : unsigned A s t = k * unsigned B s t := by
    rw [unsigned, he, he, unsigned, mul_add]
  have hd : determinant A = k^2 * determinant B := by
    simp only [determinant, hs]
    ring
  have hr : rowMass A = k * rowMass B := by rw [rowMass, hu, hu, rowMass, mul_add]
  have hc : colMass A = k * colMass B := by rw [colMass, hu, hu, colMass, mul_add]
  rw [Bound, hd, abs_mul, abs_of_nonneg (sq_nonneg _), hr, hc] at h
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hk)).mp (h.trans_eq (by ring))

theorem bound_of_four {a b w ab ad cb cd : ℝ}
    (hs : ∀ s t, 8 * signed A s t = ab + sgn t * ad + sgn s * cb + sgn s * sgn t * cd)
    (hu : ∀ s t, 8 * unsigned A s t = 1 + sgn s * a + sgn t * b + sgn s * sgn t * w)
    (hd : |ab * cd - cb * ad| ≤ w - a*b)
    (hw : w - a*b ≤ ε * (1-a) * (1-b)) :
    Bound A ε := by
  have hs' (s t : Bool) : signed A s t =
      (ab + sgn t * ad + sgn s * cb + sgn s * sgn t * cd) / 8 := by linarith only [hs s t]
  have hv : 16 * determinant A = ab * cd - cb * ad := by
    simp only [determinant, hs', DSS.sgn, Bool.false_eq_true, ↓reduceIte]
    ring
  have hr : 4 * rowMass A = 1-a := by
    have h₁ := hu false false
    have h₂ := hu false true
    norm_num [sgn] at h₁ h₂
    unfold rowMass
    linarith only [h₁,h₂]
  have hc : 4 * colMass A = 1-b := by
    have h₁ := hu false false
    have h₂ := hu true false
    norm_num [sgn] at h₁ h₂
    unfold colMass
    linarith only [h₁,h₂]
  rw [← hv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)] at hd
  rw [← hr, ← hc] at hw
  unfold Bound
  linarith only [hd, hw]

end UniqueCFT.SignedPivot
end
