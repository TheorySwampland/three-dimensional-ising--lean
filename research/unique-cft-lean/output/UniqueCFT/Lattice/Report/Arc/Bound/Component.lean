module

public import UniqueCFT.Lattice.Report.Arc.Bound.Uniform

/-! No norm on the coefficient algebra is needed. Each product
coordinate is a finite sum of products of real coordinates, with
the basis chosen only for this calculation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Radial
open scoped Classical TensorProduct

variable {A Y : Type} [CommRing A] [Algebra ℝ A] {w : Weight} {n : ℕ}

def Component (w : Weight) (f : Grid n Y A) : Prop :=
  ∀ l : A →ₗ[ℝ] ℝ, Uniform w (fun k o x z => l (f k o x z))

namespace Component

variable {f g : Grid n Y A}

theorem constant (w : Weight) (c : A) : Component (Y := Y) (n := n) w (fun _ _ _ _ => c) :=
  fun l => Uniform.constant w (l c)

theorem sub (hf : Component w f) (hg : Component w g) :
    Component w (fun k o x z => f k o x z - g k o x z) := by
  intro l
  simp only [map_sub]
  exact (hf l).sub (hg l)

theorem smul (hf : Component w f) (c : ℝ) :
    Component w (fun k o x z => c • f k o x z) := by
  intro l
  simp only [map_smul,smul_eq_mul]
  exact (Uniform.constant w c).mul (hf l)

theorem sum {ι : Type} (s : Finset ι) {F : ι → Grid n Y A}
    (hF : ∀ i, Component w (F i)) :
    Component w (fun k o x z => ∑ i ∈ s, F i k o x z) := by
  intro l
  simp only [map_sum]
  exact Uniform.sum s (F := fun i k o x z => l (F i k o x z)) (fun i => hF i l)

variable [FiniteDimensional ℝ A]

theorem mul (hf : Component w f) (hg : Component w g) :
    Component w (fun k o x z => f k o x z * g k o x z) := by
  intro l
  let b := Module.finBasis ℝ A
  have he (a c : A) : l (a*c) = ∑ i, b.coord i a * l (b i * c) := by
    conv_lhs => rw [← b.sum_repr a,Finset.sum_mul,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc,map_smul,smul_eq_mul]; rfl
  rw [show (fun k o x z => l (f k o x z * g k o x z)) =
    fun k o x z => ∑ i, b.coord i (f k o x z) * l (b i * g k o x z) from
    funext fun k => funext fun o => funext fun x => funext fun z => he _ _]
  exact Uniform.sum Finset.univ (F := fun i k o x z =>
    b.coord i (f k o x z) * l (b i * g k o x z)) fun i =>
      (hf (b.coord i)).mul (hg (l.comp (LinearMap.mulLeft ℝ (b i))))

theorem pow (hf : Component w f) (j : ℕ) :
    Component w (fun k o x z => (f k o x z)^j) := by
  induction j with
  | zero =>
    simp only [pow_zero]
    exact constant w 1
  | succ j ih =>
    simp only [pow_succ]
    exact ih.mul hf

end Component
end UniqueCFT.Report.Arc.Posterior
end
