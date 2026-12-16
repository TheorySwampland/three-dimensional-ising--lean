module

public import UniqueCFT.Entropy.Mutual.ExteriorEffect
public import UniqueCFT.Entropy.Mutual.Plane

/-! Contracting one leg of a joint density with a positive test produces
a positive, subnormalized state on the other leg. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual.Remote

open Matrix
open scoped Kronecker ComplexOrder

variable {A B : Type*} [Fintype B]

/-- Complex test on the second factor, against a real joint density. -/
def post (ρ : Matrix (A × B) (A × B) ℝ) : Matrix B B ℂ →ₗ[ℂ] Matrix A A ℂ where
  toFun T := Matrix.of fun x y => ∑ z, ∑ w, (ρ (x,z) (y,w) : ℂ) * T w z
  map_add' := by
    intro X Y
    ext i j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c X
    ext i j
    simp [Finset.mul_sum, mul_left_comm c]

theorem post_apply (ρ : Matrix (A × B) (A × B) ℝ) (T : Matrix B B ℂ) (x y : A) :
    post ρ T x y = ∑ z, ∑ w, (ρ (x,z) (y,w) : ℂ) * T w z := rfl

variable [DecidableEq B] {ρ : Matrix (A × B) (A × B) ℝ} {T : Matrix B B ℂ}

theorem post_one (ρ : Matrix (A × B) (A × B) ℝ) :
    post ρ 1 = (traceRight ρ).map Complex.ofReal := by
  ext i j
  simp [post_apply, Matrix.one_apply, mul_ite, traceRight_apply]

variable [Fintype A]

omit [DecidableEq B] in
theorem post_positive (hρ : ρ.PosSemidef) (hT : T.PosSemidef) :
    (post ρ T).PosSemidef := by
  classical
  let U : Matrix (A × B) A ℂ := Matrix.of fun p x => if p.1 = x then 1 else 0
  let f : A × B → (A × B) × B := fun p => (p, p.2)
  have hp := ((complexLift_posSemidef hρ).kronecker hT.transpose).submatrix f
  have he : post ρ T = Uᴴ * ((ρ.map Complex.ofReal ⊗ₖ Tᵀ).submatrix f f) * U := by
    ext i j
    simp only [post_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.submatrix_apply, f, U, Matrix.of_apply, Matrix.kroneckerMap_apply,
      Matrix.map_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply]
    simp [ite_mul, mul_ite]
    rw [Finset.sum_comm]
  rw [he]
  exact hp.conjTranspose_mul_mul_same U

theorem post_dominated (hρ : ρ.PosSemidef) (hT : Effect T) :
    ((traceRight ρ).map Complex.ofReal - post ρ T).PosSemidef := by
  rw [← post_one, ← map_sub]
  exact post_positive hρ hT.2

end UniqueCFT.Entropy.Mutual.Remote
end
