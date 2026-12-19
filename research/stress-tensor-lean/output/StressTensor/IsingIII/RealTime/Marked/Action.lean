module

public import StressTensor.IsingIII.RealTime.Marked.Kernel
public import UniqueCFT.Field.GNS.DilationTube
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Ring

/-! Covariance of the ordered holomorphic kernel with a single stress.
One first expands the actual Euclidean polarization. Holomorphic
uniqueness then transports both transformation laws to the tube. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Marked

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped InnerProductSpace ComplexConjugate SchwartzMap
open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport)
open scoped Topology

variable {ν : CriticalState} {ζ : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν ζ μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}

open QFTInfra.Foundation.Tube (forwardTube ForwardDirection)
open QFTInfra.WickRotationReconstruction (wickRotate)
open QFTInfra.WightmanAxiom (approach HasBoundaryValue)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (Continues orderedLabels orderedTube wickFactor)

variable {n : ℕ} {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}

open QFTInfra.OsterwalderSchraderAxiom (orderedPositiveTimeRegion)
open QFTInfra.Foundation.Minkowski (IsProperOrthochronous metricAdjoint)
open UniqueCFT.Radial (planeTurn)
open Primary.Frame (rotation rotation_apply rotation_orthogonal)

def polar (K : MixedKernel) (x : Config 2 1) (y : Config 2 n) : Tensor →ₗ[ℝ] ℝ :=
  (K 1 n x y).toLinearMap 0 0

theorem polar_apply (K : MixedKernel) (x : Config 2 1) (y : Config 2 n) (A : Tensor) :
    polar K x y A = K 1 n x y (fun _ => A) := by
  rw [polar, MultilinearMap.toLinearMap_apply]
  congr 1
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rw [Function.update_self]

theorem transformed_entry (Q : Tensor) (a b i j : Fin 3) :
    transform Q (component a b) i j = Q i a * Q j b := by
  rw [transform, component, Matrix.single_eq_single_vecMulVec_single, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.vecMul_transpose, Matrix.mulVec_single_one,
    Matrix.mulVec_single_one, Matrix.vecMulVec_apply]
  rfl

theorem expand (K : MixedKernel) (x : Config 2 1) (y : Config 2 n) (Q : Tensor) (a b : Fin 3) :
    K 1 n x y (fun _ => transform Q (component a b)) =
      ∑ i, ∑ j, (Q i a * Q j b) * K 1 n x y (fun _ => component i j) := by
  conv => lhs; rw [← polar_apply, Matrix.matrix_eq_sum_single (transform Q (component a b))]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : Matrix.single i j (Q i a * Q j b) = (Q i a * Q j b) • component i j := by
    rw [component, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [transformed_entry, he, map_smul, smul_eq_mul, polar_apply]

theorem turn (hp : IsPrimary Δ T.kernel) (k : Fin (n+1)) {Y : Config 2 (n+1)}
    (ht : StrictMono (fun u => Y u 0)) (i j : Fin 3) (t : ℝ) (a b : Fin 3) :
    T.kernel 1 n (fun _ => Y k) (rest k Y) (fun _ => component a b) =
      ∑ r, ∑ s, (rotation i j t r a * rotation i j t s b) *
        T.kernel 1 n (fun _ => planeTurn i j t (Y k))
          (rest k fun u => planeTurn i j t (Y u)) (fun _ => component r s) := by
  have he := (hp 1 n _ _ (separated k ht) (fun _ => component a b)).1
    (rotation i j t) 0 1 (rotation_orthogonal i j t) one_pos
  simp only [one_smul, add_zero, Primary.Frame.rotation_apply, Real.one_rpow, one_mul] at he
  rw [expand] at he
  exact he.symm

theorem turns_ordered {Y : Config 2 n} (ht : StrictMono (fun u => Y u 0))
    {i j : Fin 3} (hij : i ≠ j) :
    ∀ᶠ t in 𝓝 (0 : ℝ), StrictMono (fun u => planeTurn i j t (Y u) 0) := by
  have hv := Candidate.turn_tendsto Y hij
  have hc (u : Fin n) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hv u) 0
  suffices hh : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u v : Fin n, u < v →
      planeTurn i j t (Y u) 0 < planeTurn i j t (Y v) 0 from
    hh.mono fun _ hu _ _ huv => hu _ _ huv
  refine eventually_all.mpr fun u => eventually_all.mpr fun v => ?_
  by_cases huv : u < v
  · filter_upwards [(hc u).eventually_lt (hc v) (ht huv)] with _ he using fun _ => he
  exact Eventually.of_forall fun _ h => False.elim (huv h)

variable (D : Source h p ha) (M : Unit.Model μ R p) (k : Fin (n+1))
variable (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν ζ μ Δ ℓ T C)

include hℓ hT

theorem rotates : Continuation.WickRotates (kernel D M k) := by
  intro Y hY i j hij
  have ht : StrictMono (fun u => Y u 0) := fun u v huv => (hY u).2 v huv
  filter_upwards [turns_ordered ht hij.ne] with t hu a b
  rw [wick_read D M k hℓ hT a b ht]
  have hu' : StrictMono (fun u => (fun l => planeTurn i j t (Y l)) u 0) := hu
  simp_rw [wick_read D M k hℓ hT (Y := fun l => planeTurn i j t (Y l)) _ _ hu']
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul] using
    congrArg Complex.ofReal (turn hT.primary k ht i j t a b)

theorem lorentz (L : Tensor) (hL : IsProperOrthochronous L) {Z : ComplexConfig 2 (n+1)}
    (hz : Z ∈ forwardTube 2 (n+1)) (a b : Fin 3) :
    kernel D M k a b Z = ∑ i, ∑ j, ((L i a : ℂ) * (L j b : ℂ)) *
      kernel D M k i j (Candidate.act (Candidate.liftMatrix L) Z) :=
  Continuation.lorentz (holomorphic D M k) (rotates D M k hℓ hT) L hL Z hz a b

theorem scaled (r : ℝ) (hr : 0 < r) (a b : Fin 3) :
    ∀ Z ∈ forwardTube 2 (n+1), kernel D M k a b (r • Z) =
      ((r ^ (-(3 + (n : ℝ) * Δ)) : ℝ) : ℂ) * kernel D M k a b Z := by
  have hd : Differentiable ℂ (fun z : ComplexConfig 2 (n+1) => r • z) := by
    simp_rw [← Complex.coe_smul]
    fun_prop
  have hh := holomorphic D M k a b
  refine Continuation.eq_of_wick
    (F := fun z => kernel D M k a b (r • z))
    (G := fun z => ((r ^ (-(3 + (n : ℝ) * Δ)) : ℝ) : ℂ) * kernel D M k a b z)
    (hh.comp hd.differentiableOn (fun _ hz => GNS.tube_smul hr hz))
    (hh.const_mul _) ?_
  intro Y hY
  have ht : StrictMono (fun u => Y u 0) := fun u v huv => (hY u).2 v huv
  have hs : StrictMono (fun u => (r • Y) u 0) :=
    fun _ _ huv => mul_lt_mul_of_pos_left (ht huv) hr
  have hw : r • wickRotate Y = wickRotate (r • Y) := by
    funext i j
    by_cases hj : j = 0 <;> simp [wickRotate, hj, Complex.real_smul]
    ring
  have he := (hT.primary 1 n _ _ (separated k ht) (fun _ => component a b)).1
    1 0 r (by simp) hr
  simp only [Matrix.one_mulVec, add_zero, transform, Matrix.one_mul, Matrix.transpose_one,
    Nat.cast_one, mul_one] at he
  have he' : T.kernel 1 n (fun _ => (r • Y) k) (rest k (r • Y)) (fun _ => component a b) =
      r ^ (-(3 + (n : ℝ) * Δ)) * T.kernel 1 n (fun _ => Y k) (rest k Y)
        (fun _ => component a b) := he
  rw [hw, wick_kernel D M k hℓ hT a b hs, wick_kernel D M k hℓ hT a b ht,
    he', Complex.ofReal_mul, mul_left_comm]

end StressTensor.IsingIII.RealTime.Marked
end

set_option pp.proofs true

#check @StressTensor.IsingIII.RealTime.Marked.polar
#check @StressTensor.IsingIII.RealTime.Marked.polar_apply
#check @StressTensor.IsingIII.RealTime.Marked.transformed_entry
#check @StressTensor.IsingIII.RealTime.Marked.expand
#check @StressTensor.IsingIII.RealTime.Marked.turn
#check @StressTensor.IsingIII.RealTime.Marked.turns_ordered
#check @StressTensor.IsingIII.RealTime.Marked.rotates
#check @StressTensor.IsingIII.RealTime.Marked.lorentz
#check @StressTensor.IsingIII.RealTime.Marked.scaled

#print axioms StressTensor.IsingIII.RealTime.Marked.polar
#print axioms StressTensor.IsingIII.RealTime.Marked.polar_apply
#print axioms StressTensor.IsingIII.RealTime.Marked.transformed_entry
#print axioms StressTensor.IsingIII.RealTime.Marked.expand
#print axioms StressTensor.IsingIII.RealTime.Marked.turn
#print axioms StressTensor.IsingIII.RealTime.Marked.turns_ordered
#print axioms StressTensor.IsingIII.RealTime.Marked.rotates
#print axioms StressTensor.IsingIII.RealTime.Marked.lorentz
#print axioms StressTensor.IsingIII.RealTime.Marked.scaled
