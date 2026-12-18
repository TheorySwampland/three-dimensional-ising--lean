module

public import StressTensor.Separation.Region

/-! Local analytic statements to be checked for the magnetic matrix
element, including the same statements in the presence of spectator
pairs. No conclusion about separated products is assumed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Filter QFTInfra.Foundation UniqueCFT.Radial
open scoped Topology

def offset (z w : Point 2) (t : ℝ) (u : ℂ) := z + t • plane w u

def double (E : MatrixElement) (a b : Fin 4) (z w : Point 2) (t : ℝ) (u v : ℂ) : ℂ :=
  U E a b z (offset z w t u) (offset z w t v)

def single (E : MatrixElement) (a : Fin 4) (z : Point 2) (x : Point 2) : ℂ :=
  C E a x z []

def contact (E : MatrixElement) (x z y : Point 2) (r : ℝ) :=
  C (C E 1 x (z + r • axis 0)) 1 z y []

def normalization (Δ τ t : ℝ) : ℂ := (τ : ℂ) / power (2*Δ) t

theorem normalization_ne {t τ : ℝ} (ht : 0 < t) (hτ : τ ≠ 0) (Δ : ℝ) :
    normalization Δ τ t ≠ 0 :=
  div_ne_zero (Complex.ofReal_ne_zero.mpr hτ)
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht _).ne')

structure Rule (Δ τ : ℝ) (s : ℕ → Finset ℝ) (E : MatrixElement)
    (D : Set (Point 2)) : Prop where
  symmetric : Symmetric E
  analytic : ∀ a, a ≠ 0 → ∀ z ∈ D, Extends D (single E a z)
  expansion : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → ∀ z ∈ D, ∀ w : Point 2,
    ∀ᶠ t : ℝ in 𝓝[>] 0, Expansion Δ s (double E a b z w t)
      (fun u => normalization Δ τ t * single E (op a b) z (offset z w t u))
  fusion : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∀ z ∈ remove D x y,
    Tendsto (fun r : ℝ => r ^ (2*Δ) * contact E x z y r) (𝓝[>] 0)
      (𝓝 (τ * C E 0 x y []))

/-- A spectator occupies one chamber point for B or two for C.
No two spectators occupy the same orbit. -/
inductive Spectator (E : MatrixElement) (D : Set (Point 2)) :
    MatrixElement → Set (Point 2) → Prop where
  | nil : Spectator E D E D
  | insert {F U} (p : Spectator E D F U) {a : Fin 4} {x y : Point 2}
      (hx : x ∈ U) (hy : y ∈ U) (ha : a ≠ 0 ∨ x ≠ y) :
      Spectator E D (C F a x y) (remove U x y)

def Stable (Δ τ : ℝ) (s : ℕ → Finset ℝ) (E : MatrixElement) (D : Set (Point 2)) :=
  ∀ {F U}, Spectator E D F U → Rule Δ τ s F U

variable {Δ τ : ℝ} {s : ℕ → Finset ℝ} {E F G : MatrixElement} {D U W : Set (Point 2)}
    {a : Fin 4} {x y : Point 2}

theorem Spectator.trans (h : Spectator E D F U) (h' : Spectator F U G W) : Spectator E D G W := by
  induction h' with
  | nil => exact h
  | insert _ hx hy ha ih => exact ih.insert hx hy ha

theorem Stable.rule (h : Stable Δ τ s E D) : Rule Δ τ s E D := h .nil

theorem Stable.insert (h : Stable Δ τ s E D) (hx : x ∈ D) (hy : y ∈ D)
    (ha : a ≠ 0 ∨ x ≠ y) : Stable Δ τ s (C E a x y) (remove D x y) :=
  fun hp => h ((Spectator.nil.insert hx hy ha).trans hp)

theorem Stable.bond (h : Stable Δ τ s E D) (hx : x ∈ D) (ha : a ≠ 0) :
    Stable Δ τ s (B E a x) (remove D x x) := h.insert hx hx (.inl ha)

theorem split_nonzero (c : Fin 4) (hc : c ≠ 0) :
    ∃ a b : Fin 4, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ op a b = c := by
  exact (by decide : ∀ c : Fin 4, c ≠ 0 →
    ∃ a b : Fin 4, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ op a b = c) c hc

end StressTensor.Separation
end
