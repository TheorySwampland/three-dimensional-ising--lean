module

public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Dilation.Test
public import UniqueCFT.Conformal.Domain.PlaneBoundaryLaplaceWord
public import UniqueCFT.Conformal.Domain.PlaneBoundaryCone
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Dilation acts by the same change of momenta on the physics Fourier
transform and on the ordered Fourier–Laplace transform. This gives a
matching joint test after dilation, without choosing an extension off
the positive cumulative-energy cone. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Magnetic

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open OSReconstruction MeasureTheory

variable {n : ℕ} {r : ℝ}

private theorem pointWave_smul (r : ℝ) (x ξ : Point 2) :
    Wick.pointWave (r • x) ξ = Wick.pointWave x (r • ξ) := by
  simp only [Wick.pointWave, Wick.damping, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, mul_left_comm, mul_comm]

/-- Transport acts on all point momenta at once. -/
theorem wordLaplace_pushWord (hr : 0 < r) (u : OrderedTest n) (ξ : Config 2 n) :
    Wick.wordLaplace (pushWord hr u) ξ = Wick.wordLaplace u (r • ξ) := by
  unfold Wick.wordLaplace
  refine Finset.prod_congr rfl fun i _ => ?_
  change Wick.pointLaplace (Diamond.pushScale r (u.f i)) (ξ i) =
    Wick.pointLaplace (u.f i) (r • ξ i)
  simpa only [Wick.pointLaplace, Complex.real_smul, pointWave_smul, mul_comm] using
    Diamond.integral_pushScale hr (u.f i) (fun x => Wick.pointWave x (ξ i))

private theorem density_integral (hr : 0 < r) (g : (Fin (n * 3) → ℝ) → ℂ) :
    (∫ x : Fin (n * 3) → ℝ, ((r^3)⁻¹)^n • g (r⁻¹ • x)) = ∫ x, g x := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Fin (n * 3) → ℝ)) :=
    Measure.pi.isAddHaarMeasure (fun _ => (volume : Measure ℝ))
  have hd : Module.finrank ℝ (Fin (n * 3) → ℝ) = 3 * n := by simp [Nat.mul_comm]
  rw [integral_smul, Measure.integral_comp_inv_smul_of_nonneg volume g hr.le,
    hd, pow_mul, inv_pow, inv_smul_smul₀ (pow_ne_zero _ (pow_ne_zero _ hr.ne'))]

/-- The joint Jacobian cancels the volume change in the physics
Fourier transform, including in degree zero. -/
theorem physics_jointPush (hr : 0 < r) (φ : Test 2 n) (ξ : Config 2 n) :
    Wick.physics (jointPush n hr φ) ξ = Wick.physics φ (r • ξ) := by
  have hc (a b : ℝ) : (↑(r⁻¹ * a) : ℂ) * ↑(r * b) = (a : ℂ) * ↑b := by
    rw [← Complex.ofReal_mul, mul_mul_mul_comm, inv_mul_cancel₀ hr.ne', one_mul,
      Complex.ofReal_mul]
  rw [Wick.physics_apply, Wick.physics_apply, ← physicsFourierFlatCLM_integral,
    ← physicsFourierFlatCLM_integral]
  conv_rhs => rw [← density_integral (n := n) hr]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [OSReconstruction.flattenSchwartzNPoint_apply, jointPush_apply, map_smul,
    Pi.smul_apply, smul_eq_mul, hc, Complex.real_smul, mul_left_comm]

/-- Positive scaling preserves all cumulative energy inequalities. -/
theorem positiveMomenta_smul (hr : 0 < r) {ξ : Config 2 n} (hξ : Wick.PositiveMomenta ξ) :
    Wick.PositiveMomenta (r • ξ) := by
  intro i
  change 0 ≤ Wick.momenta (r • ξ) i 0
  rw [map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg hr.le (hξ i)

/-- Both transports give the same Fourier–Laplace representative. -/
theorem matches_pushWord (hr : 0 < r) {u : OrderedTest n} {φ : Test 2 n}
    (hφ : Wick.Matches (Wick.orderedSource u) φ) :
    Wick.Matches (Wick.orderedSource (pushWord hr u)) (jointPush n hr φ) := by
  apply Wick.matches_of_physics
  intro ξ hξ
  rw [Wick.laplace_word _ hξ, wordLaplace_pushWord hr, physics_jointPush hr,
    hφ.wordLaplace_eq (positiveMomenta_smul hr hξ)]

end StressTensor.IsingIII.OPE.Buffered.Magnetic
end
