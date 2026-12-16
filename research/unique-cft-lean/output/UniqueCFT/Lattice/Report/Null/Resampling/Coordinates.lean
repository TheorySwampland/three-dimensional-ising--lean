module

public import UniqueCFT.Lattice.Report.Null.Resampling.Control

/-! No norm on the coefficient algebra is needed. Each product
coordinate is a finite sum of products of real coordinates, with
the basis chosen only for this calculation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Radial
open scoped Classical TensorProduct

variable {A Y : Type} [CommRing A] [Algebra ℝ A] {w : Weight}

def Coordinates (w : Weight) (f : Family Y A) : Prop :=
  ∀ l : A →ₗ[ℝ] ℝ, Controlled w (fun k x z => l (f k x z))

namespace Coordinates

variable {f g : Family Y A}

theorem constant (w : Weight) (c : A) : Coordinates (Y := Y) w (fun _ _ _ => c) :=
  fun l => Controlled.constant w (l c)

theorem sub (hf : Coordinates w f) (hg : Coordinates w g) :
    Coordinates w (fun k x z => f k x z - g k x z) := by
  intro l
  simp only [map_sub]
  exact (hf l).sub (hg l)

theorem smul (hf : Coordinates w f) (c : ℝ) :
    Coordinates w (fun k x z => c • f k x z) := by
  intro l
  simp only [map_smul,smul_eq_mul]
  exact (Controlled.constant w c).mul (hf l)

theorem sum {ι : Type} (s : Finset ι) {F : ι → Family Y A}
    (hF : ∀ i, Coordinates w (F i)) :
    Coordinates w (fun k x z => ∑ i ∈ s, F i k x z) := by
  intro l
  simp only [map_sum]
  exact Controlled.sum s (F := fun i k x z => l (F i k x z)) (fun i => hF i l)

variable [FiniteDimensional ℝ A]

theorem mul (hf : Coordinates w f) (hg : Coordinates w g) :
    Coordinates w (fun k x z => f k x z * g k x z) := by
  intro l
  let b := Module.finBasis ℝ A
  have he (a c : A) : l (a*c) = ∑ i, b.coord i a * l (b i * c) := by
    conv_lhs => rw [← b.sum_repr a,Finset.sum_mul,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc,map_smul,smul_eq_mul]; rfl
  rw [show (fun k x z => l (f k x z * g k x z)) =
    fun k x z => ∑ i, b.coord i (f k x z) * l (b i * g k x z) from
    funext fun k => funext fun x => funext fun z => he _ _]
  exact Controlled.sum Finset.univ (F := fun i k x z =>
    b.coord i (f k x z) * l (b i * g k x z)) fun i =>
      (hf (b.coord i)).mul (hg (l.comp (LinearMap.mulLeft ℝ (b i))))

theorem pow (hf : Coordinates w f) (j : ℕ) :
    Coordinates w (fun k x z => (f k x z)^j) := by
  induction j with
  | zero =>
    simp only [pow_zero]
    exact constant w 1
  | succ j ih =>
    simp only [pow_succ]
    exact ih.mul hf

end Coordinates
end UniqueCFT.Report.Null.Resampling
end
