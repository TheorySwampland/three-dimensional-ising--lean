module

public import UniqueCFT.Conformal.ObservationBoundRangeBox
public import UniqueCFT.Lattice.Overlap.Input
public import UniqueCFT.Observation.MixtureExperiment

/-! A finite free-box experiment for one change of patch. Directions in
the smaller observation array are extended by zero. Both endpoints use
the same exterior report, whereas the actual input uses its own report
in the same orthogonal splitting. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open QFTModel.Ising3D Mixture Overlap MeasureTheory ProbabilityTheory

variable {B F : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {S D : Finset Site}

/-- Exterior and interior parts of one sensor family. -/
def splitSignal (a : ↥S → B) (b : ↥S → F) (σ : Spin.Pattern S) : WithLp 2 (B × F) :=
  WithLp.toLp 2 (Signal.linear a Spin.value σ, Signal.linear b Spin.value σ)

/-- A free-box model with all inactive vertices retained. -/
def boxExperiment (D : Finset Site) (a u : ↥S → B) (b₀ b₁ g : ↥S → F) :
    LocalExperiment (WithLp 2 (B × F)) B F (Spin.Pattern D) (Spin.Pattern D) where
  L := LinearIsometryEquiv.refl ℝ _
  p := Gibbs.gridPrior D
  q := Gibbs.gridPrior D
  hp := Gibbs.gridPrior_nonneg D
  hq := Gibbs.gridPrior_nonneg D
  hp1 := Gibbs.gridPrior_sum D
  hq1 := Gibbs.gridPrior_sum D
  S := splitSignal (Spin.boxArray D a) (Spin.boxArray D b₀)
  T := splitSignal (Spin.boxArray D a) (Spin.boxArray D b₁)
  U := splitSignal (Spin.boxArray D u) (Spin.boxArray D g)
  same := rfl

theorem splitSignal_boxArray (hS : S ⊆ D) (a : ↥S → B) (b : ↥S → F) :
    splitSignal (Spin.boxArray D a) (Spin.boxArray D b) =
      splitSignal a b ∘ Spin.boxPattern hS := by
  funext σ
  exact congrArg (WithLp.toLp 2) (Prod.ext (Spin.linear_boxArray_eq hS a σ)
    (Spin.linear_boxArray_eq hS b σ))

theorem boxExperiment_first (hS : S ⊆ D) (a u : ↥S → B) (b₀ b₁ g : ↥S → F) :
    (boxExperiment D a u b₀ b₁ g).S = splitSignal a b₀ ∘ Spin.boxPattern hS :=
  splitSignal_boxArray hS a b₀

theorem boxExperiment_last (hS : S ⊆ D) (a u : ↥S → B) (b₀ b₁ g : ↥S → F) :
    (boxExperiment D a u b₀ b₁ g).T = splitSignal a b₁ ∘ Spin.boxPattern hS :=
  splitSignal_boxArray hS a b₁

theorem boxExperiment_input (hS : S ⊆ D) (a u : ↥S → B) (b₀ b₁ g : ↥S → F) :
    (boxExperiment D a u b₀ b₁ g).U = splitSignal u g ∘ Spin.boxPattern hS :=
  splitSignal_boxArray hS u g

variable (D : Finset Site) (a u : ↥S → B) (b₀ b₁ g : ↥S → F)

/-- The posterior is exactly the one used in the lattice correlation
bounds. No new law on the unobserved spins is needed. -/
theorem boxExperiment_prior :
    (boxExperiment D a u b₀ b₁ g).prior = exteriorPrior (Spin.boxArray D a) := rfl

theorem boxExperiment_first_signal :
    interiorSignal (boxExperiment D a u b₀ b₁ g).L (boxExperiment D a u b₀ b₁ g).S =
      Signal.linear (Spin.boxArray D b₀) (Gibbs.spin id) := rfl

theorem boxExperiment_last_signal :
    interiorSignal (boxExperiment D a u b₀ b₁ g).L (boxExperiment D a u b₀ b₁ g).T =
      Signal.linear (Spin.boxArray D b₁) (Gibbs.spin id) := rfl

theorem boxExperiment_firstAt (t : ℝ) :
    (boxExperiment D a u b₀ b₁ g).firstAt t =
      conditionalDensity (exteriorPrior (Spin.boxArray D a))
        (fun σ => t • Signal.linear (Spin.boxArray D b₀) (Gibbs.spin id) σ) := rfl

theorem boxExperiment_lastAt (t : ℝ) :
    (boxExperiment D a u b₀ b₁ g).lastAt t =
      conditionalDensity (exteriorPrior (Spin.boxArray D a))
        (fun σ => t • Signal.linear (Spin.boxArray D b₁) (Gibbs.spin id) σ) := rfl

theorem boxExperiment_first_density :
    (boxExperiment D a u b₀ b₁ g).first =
      conditionalDensity (exteriorPrior (Spin.boxArray D a))
        (Signal.linear (Spin.boxArray D b₀) (Gibbs.spin id)) := rfl

theorem boxExperiment_last_density :
    (boxExperiment D a u b₀ b₁ g).last =
      conditionalDensity (exteriorPrior (Spin.boxArray D a))
        (Signal.linear (Spin.boxArray D b₁) (Gibbs.spin id)) := rfl

theorem boxExperiment_input_density :
    (boxExperiment D a u b₀ b₁ g).input =
      conditionalDensity (exteriorPrior (Spin.boxArray D u))
        (Signal.linear (Spin.boxArray D g) (Gibbs.spin id)) := rfl

variable [MeasurableSpace B] [FiniteDimensional ℝ B]

theorem boxExperiment_outsideLaw :
    (boxExperiment D a u b₀ b₁ g).outsideLaw = Overlap.inputLaw (Spin.boxArray D u) := rfl

variable [MeasurableSpace F] [FiniteDimensional ℝ F]

theorem boxExperiment_reference :
    (boxExperiment D a u b₀ b₁ g).reference =
      (Overlap.inputLaw (Spin.boxArray D u)).prod (stdGaussian F) := rfl

end UniqueCFT.Observation.Deformation
end
