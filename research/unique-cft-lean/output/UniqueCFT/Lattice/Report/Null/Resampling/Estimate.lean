module

public import UniqueCFT.Lattice.Report.Null.Resampling.Expectation

/-! Every coordinate of the finite-ring Gibbs correction has a
polynomial bound and an exponentially decreasing exterior modulus.
Only the nilpotence order and a fixed finite basis enter the proof. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Radial
open scoped Classical TensorProduct

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [Fintype Y]
    (B : Base A) (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)

theorem delta_coordinates : Coordinates w (delta B w a q) := by
  intro l
  simp only [delta,map_sub,energy_apply,Algebra.algebraMap_eq_smul_one,map_smul,smul_eq_mul]
  exact (score_controlled w a (coefficient l q)).sub
    ((score_controlled w a (realPart B q)).mul (Controlled.constant w (l 1)))

variable [FiniteDimensional ℝ A]

theorem exponential_coordinates : Coordinates w (exponential B w a q) :=
  Coordinates.sum (Finset.range B.order) (F := fun j k x z =>
    (j.factorial : ℝ)⁻¹ • (delta B w a q k x z)^j) fun j =>
      ((delta_coordinates B w a q).pow j).smul _

theorem reciprocal_coordinates :
    Coordinates (Y := Y) w (fun k x _ => reciprocal B w a q k x) := by
  have hn := average_coordinates B w a q (exponential_coordinates B w a q)
  exact Coordinates.sum (Finset.range B.order) (F := fun j k x _ =>
    (1 - normalizer B w a q k x)^j) fun j =>
      ((Coordinates.constant w 1).sub hn).pow j

theorem correction_coordinates : Coordinates w (correction B w a q) :=
  (reciprocal_coordinates B w a q).mul (exponential_coordinates B w a q)

theorem estimate (l : A →ₗ[ℝ] ℝ) :
    ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      (∀ x z, |l (correction B w a q k x z)| ≤ C*(1+(k:ℝ))^d) ∧
      ∀ h : ℕ, k ≤ h → ∀ x y, (∀ i ∈ box h, x i = y i) →
      (∀ z, |l (correction B w a q k x z - correction B w a q k y z)| ≤
        C*(1+(k:ℝ))^d*w.value⁻¹^(h-k)) ∧
      ∑ z, |p B w a q k x z - p B w a q k y z| ≤ C*(1+(k:ℝ))^d*w.value⁻¹^(h-k) := by
  simp only [map_sub]
  exact joint_control B w a q (correction_coordinates B w a q l)

end UniqueCFT.Report.Null.Resampling
end
