module

public import StressTensor.Unitarity.Turn.Scalar
public import StressTensor.Unitarity.Finite
public import StressTensor.Unitarity.Turn.Velocity

/-! Infinitesimal rotations on each finite-dimensional primary space.
The angle in the lattice radial formalization is half the physical angle,
so the generator J is one half of the derivative. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p m μ)
    (hcf : IsConformalField μ Δ) {i j : Fin 3}

def primTurn (d : ℝ) (i j : Fin 3) (t : ℝ) :
    prim hμ hcf.1 d →ₗᵢ[ℝ] prim hμ hcf.1 d where
  toFun x := ⟨turn hμ i j t x.val, (prim_primary hμ hcf.1 d x).turn_primary hμ i j t⟩
  map_add' x y := Subtype.ext (map_add (turn hμ i j t) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (turn hμ i j t) c x.val)
  norm_map' x := (turn hμ i j t).norm_map x.val

@[simp] theorem primTurn_val (i j : Fin 3) (t : ℝ) (x : prim hμ hcf.1 d) :
    (primTurn hμ hcf d i j t x).val = turn hμ i j t x.val := rfl

@[simp] theorem primTurn_zero (i j : Fin 3) (x : prim hμ hcf.1 d) :
    primTurn hμ hcf d i j 0 x = x := Subtype.ext (turn_zero hμ i j x.val)

theorem prim_generator_exists (d : ℝ) (hij : i ≠ j) :
    ∃ J : prim hμ hcf.1 d →ₗ[ℝ] prim hμ hcf.1 d,
      (∀ x, HasDerivAt (fun t => primTurn hμ hcf d i j t x) ((2:ℝ) • J x) 0) ∧
      ∀ x y, ⟪J x, y⟫ = -⟪x, J y⟫ := by
  have := prim_finite hμ hcf d
  refine generator_exists (E := ↥(prim hμ hcf.1 d)) (primTurn hμ hcf d i j)
    (primTurn_zero hμ hcf i j) ?_
  exact fun x y => turn_inner_differentiable hμ hcf (prim_primary hμ hcf.1 d x)
    (prim_primary hμ hcf.1 d y) hij

/-- Generator in physical angular units. The diagonal is zero by definition. -/
def J (d : ℝ) (i j : Fin 3) : prim hμ hcf.1 d →ₗ[ℝ] prim hμ hcf.1 d :=
  if h : i ≠ j then (prim_generator_exists hμ hcf d h).choose else 0

@[simp] theorem J_self (d : ℝ) (i : Fin 3) : J hμ hcf d i i = 0 := by simp [J]

theorem J_deriv_prim (hij : i ≠ j) (x : prim hμ hcf.1 d) :
    HasDerivAt (fun t => primTurn hμ hcf d i j t x) ((2 : ℝ) • J hμ hcf d i j x) 0 := by
  rw [J, dite_eq_left hij]
  exact (prim_generator_exists hμ hcf d hij).choose_spec.1 x

private theorem lift_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Submodule ℝ E) {v : P} {f : ℝ → P}
    (h : HasDerivAt f ((2:ℝ) • v) 0) :
    HasDerivAt (fun t => (f t).val) ((2 : ℝ) • v.val) 0 := by
  have ht := P.subtypeL.hasFDerivAt.comp_hasDerivAt (0:ℝ) h
  exact ht

theorem J_deriv (hij : i ≠ j) (x : prim hμ hcf.1 d) :
    HasDerivAt (fun t => turn hμ i j t x.val) ((2 : ℝ) • (J hμ hcf d i j x).val) 0 :=
  lift_deriv (prim hμ hcf.1 d) (v := J hμ hcf d i j x)
    (f := fun t => primTurn hμ hcf d i j t x) (J_deriv_prim hμ hcf hij x)

theorem J_skew (i j : Fin 3) (x y : prim hμ hcf.1 d) :
    ⟪J hμ hcf d i j x, y⟫ = -⟪x, J hμ hcf d i j y⟫ := by
  by_cases hij : i = j
  · subst j
    simp
  rw [J, dite_eq_left hij]
  exact (prim_generator_exists hμ hcf d hij).choose_spec.2 x y

end StressTensor.Unitarity
end
