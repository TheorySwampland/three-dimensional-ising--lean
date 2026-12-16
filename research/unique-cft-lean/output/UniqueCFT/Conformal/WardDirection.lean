module

public import UniqueCFT.Conformal.Infinitesimal

/-! The Ward identity is linear in the infinitesimal parameter.
It can therefore be checked on the three coordinate vectors separately. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory

/-- Scalar Ward identity for a prescribed Euclidean direction. -/
def WardInDirection (Δ : ℝ) (K : CorrelationKernel) (b : Point 2) : Prop :=
  ∀ (n : ℕ) (x : Config 2 n), Function.Injective x →
    fderiv ℝ (K n) x (fun i => wardVector b (x i)) + (2 * Δ * ∑ i, b ⬝ᵥ x i) * K n x = 0

theorem wardVector_add (b c y : Point 2) :
    wardVector (b + c) y = wardVector b y + wardVector c y := by
  simp only [wardVector, add_dotProduct, mul_add, add_smul, smul_add]
  abel

theorem wardVector_smul (r : ℝ) (b y : Point 2) :
    wardVector (r • b) y = r • wardVector b y := by
  simp only [wardVector, smul_dotProduct, smul_eq_mul, smul_sub, smul_smul]
  rw [mul_left_comm, mul_comm (sqLength y)]

variable {Δ : ℝ} {K : CorrelationKernel} {b c : Point 2}

theorem WardInDirection.add (hb : WardInDirection Δ K b) (hc : WardInDirection Δ K c) :
    WardInDirection Δ K (b + c) := by
  intro n x hx
  rw [show (fun i => wardVector (b + c) (x i)) =
        (fun i => wardVector b (x i)) + (fun i => wardVector c (x i))
        from funext fun i => wardVector_add b c (x i), map_add]
  simp only [add_dotProduct, Finset.sum_add_distrib, mul_add, add_mul]
  rw [add_add_add_comm, hb n x hx, hc n x hx, add_zero]

theorem WardInDirection.smul (hb : WardInDirection Δ K b) (r : ℝ) :
    WardInDirection Δ K (r • b) := by
  intro n x hx
  rw [show (fun i => wardVector (r • b) (x i)) =
        r • (fun i => wardVector b (x i)) from funext fun i => wardVector_smul r b (x i),
      map_smul]
  simp only [smul_dotProduct, smul_eq_mul, ← Finset.mul_sum]
  linear_combination r * hb n x hx

/-- An axis-by-axis check suffices for covariance in all directions. -/
theorem ward_identity_of_axes
    (h : ∀ j : Fin 3, WardInDirection Δ K (Pi.single j 1)) :
    WardIdentity Δ K := by
  intro n x hx b
  have e : b = (b 0) • (Pi.single 0 1 : Point 2) +
      (b 1) • (Pi.single 1 1 : Point 2) + (b 2) • (Pi.single 2 1 : Point 2) := by
    funext i
    fin_cases i <;> simp
  rw [e]
  have h01 := ((h 0).smul (b 0)).add ((h 1).smul (b 1))
  exact (h01.add ((h 2).smul (b 2))) n x hx

end UniqueCFT
end
