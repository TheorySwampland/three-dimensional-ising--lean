module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Module

/-! Elementary Casimir calculation for three rotation generators. The
operator on triples is self-adjoint in the sum inner product. Its shifted
square differs from the Casimir by a term killed by the shift. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coordinate generators, measured in the physical rotation angle. -/
structure Angular (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  X : E →ₗ[ℝ] E
  Y : E →ₗ[ℝ] E
  Z : E →ₗ[ℝ] E
  XY : ∀ u, X (Y u) - Y (X u) = Z u
  YZ : ∀ u, Y (Z u) - Z (Y u) = X u
  ZX : ∀ u, Z (X u) - X (Z u) = Y u
  skewX : ∀ u v, ⟪X u,v⟫ = -⟪u,X v⟫
  skewY : ∀ u v, ⟪Y u,v⟫ = -⟪u,Y v⟫
  skewZ : ∀ u v, ⟪Z u,v⟫ = -⟪u,Z v⟫

namespace Angular

abbrev Row (E : Type*) := E × E × E

variable (A : Angular E)

def C (x : E) : E := -(A.X (A.X x)) - A.Y (A.Y x) - A.Z (A.Z x)

def M (v : Row E) : Row E := (A.C v.1, A.C v.2.1, A.C v.2.2)

def L : Row E →ₗ[ℝ] Row E where
  toFun v := (A.X v.2.1 + A.Y v.2.2, A.Z v.2.2 - A.X v.1, -A.Y v.1 - A.Z v.2.1)
  map_add' v w := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
    apply Prod.ext
    · dsimp; abel
    · apply Prod.ext <;> dsimp <;> abel
  map_smul' t v := by
    ext <;> simp [smul_add, smul_sub]

theorem L_apply (v : Row E) : A.L v =
    (A.X v.2.1 + A.Y v.2.2, A.Z v.2.2 - A.X v.1, -A.Y v.1 - A.Z v.2.1) := rfl

def D (v : Row E) : E := A.Z v.1 - A.Y v.2.1 + A.X v.2.2

def R (x : E) : Row E := (A.Z x, -A.Y x, A.X x)

theorem L_R (x : E) : A.L (A.R x) = -A.R x := by
  rw [L_apply, R]
  apply Prod.ext
  · dsimp
    rw [map_neg, ← A.XY x]
    abel
  · apply Prod.ext
    · dsimp
      rw [A.ZX x, neg_neg]
    · dsimp
      rw [map_neg, ← A.YZ x]
      abel

theorem L_square (v : Row E) :
    A.L (A.L v) + A.L v = A.M v + A.R (A.D v) := by
  simp only [L_apply, M, C, R, D, map_add, map_sub, map_neg]
  apply Prod.ext
  · dsimp
    rw [sub_eq_iff_eq_add.mp (A.YZ v.2.1), sub_eq_iff_eq_add.mp (A.ZX v.2.2)]
    abel
  · apply Prod.ext
    · dsimp
      rw [sub_eq_iff_eq_add.mp (A.YZ v.1), sub_eq_iff_eq_add.mp (A.XY v.2.2)]
      abel
    · dsimp
      rw [sub_eq_iff_eq_add.mp (A.ZX v.1), sub_eq_iff_eq_add.mp (A.XY v.2.1)]
      abel

/-- The cubic identity (L+1)(L²+L−M) = 0. -/
theorem cubic (v : Row E) :
    A.L (A.L (A.L v)) + (2:ℝ) • A.L (A.L v) + A.L v = A.L (A.M v) + A.M v := by
  have h := congrArg A.L (A.L_square v)
  rw [map_add, map_add, L_R] at h
  rw [two_smul, ← add_assoc, add_assoc _ (A.L (A.L v)) (A.L v), h, A.L_square]
  abel

/-- A quadratic test polynomial with roots −1 and 2. -/
def P (v : Row E) : Row E := A.L (A.L v) - A.L v - (2:ℝ) • v

theorem shift_three (v : Row E) :
    A.L (A.P v) + (3:ℝ) • A.P v =
      A.L (A.M v - (6:ℝ) • v) + (A.M v - (6:ℝ) • v) := by
  have h := A.cubic v
  rw [P, map_sub, map_sub, map_smul, map_sub, map_smul]
  rw [show A.L (A.L (A.L v)) =
    A.L (A.M v) + A.M v - A.L v - (2:ℝ) • A.L (A.L v) from by
      rw [← h, add_sub_cancel_right, add_sub_cancel_right]]
  module

theorem shift_one (v : Row E) : A.L (A.P v) + A.P v =
    A.L (A.M v) + A.M v - (2:ℝ) • A.L (A.L v) - (4:ℝ) • A.L v - (2:ℝ) • v := by
  have h := A.shift_three v
  rw [map_sub, map_smul] at h
  rw [eq_sub_of_add_eq h, P]
  module

def e₀ (u : E) : Row E := (u, 0, 0)
def e₁ (u : E) : Row E := (0, u, 0)
def e₂ (u : E) : Row E := (0, 0, u)

def trace (F : Row E → Row E) (u : E) : E :=
  (F (e₀ u)).1 + (F (e₁ u)).2.1 + (F (e₂ u)).2.2

@[simp] theorem C_zero : A.C 0 = 0 := by simp [C]

theorem trace_P (u : E) : trace A.P u = (2:ℝ) • A.C u - (6:ℝ) • u := by
  simp [trace, P, L_apply, e₀, e₁, e₂, C]
  module

theorem trace_shift_one (u : E) :
    trace (fun v => A.L (A.P v) + A.P v) u = -A.C u - (6:ℝ) • u := by
  simp only [trace, shift_one]
  simp [L_apply, M, e₀, e₁, e₂, C]
  module

end Angular
end StressTensor.Unitarity
end
