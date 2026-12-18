module

public import StressTensor.Affine.Score
public import StressTensor.Affine.Translation.Bound

/-! A localized tangent has zero exterior component. We leave both the
exterior and interior reports in the original Euclidean space by filling
unused coordinates with independent standard Gaussians. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Norm

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open UniqueCFT.Observation.Mixture
open Translation (IntegralBound)

/-- Differentiated tensor coordinate, including every ordered tuple with
repetitions. -/
def tangentMoment {Ω I : Type*} [Fintype Ω] (p : Ω → ℝ)
    (S V : Ω → EuclideanSpace ℝ I) (n : ℕ) (t : Fin n → I) : ℝ :=
  ∑ ω, p ω * ∑ j, V ω (t j) * ∏ i ∈ Finset.univ.erase j, S ω (t i)

/-- A geometric fourth-moment estimate for the squared norm of each
differentiated tensor. The factor 16 allows Gaussian amplification. -/
def CoefficientBound {Ω I Y : Type*} [Fintype Ω] [Fintype I] [MeasurableSpace Y]
    (ρ : Measure Y) (p : Y → Ω → ℝ) (S V : Ω → EuclideanSpace ℝ I) (C : ℝ) : Prop :=
  ∀ n : ℕ, IntegralBound ρ (fun y => (∑ t : Fin n → I, tangentMoment (p y) S V n t ^ 2) ^ 2)
    ((C * (n.factorial : ℝ) * (1 / 16 : ℝ) ^ n) ^ 2)

/-- Scalar velocity in one of the three coordinate directions. -/
def axis (v : Site → ℝ) (d : Fin 3) (i : Site) : Point 2 :=
  v i • Pi.single d 1

variable (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)

/-- The lattice part of a small cube, including any pieces of the
boundary of the experimental domain. -/
def patch (s : ℕ) (l : ℝ) (x : Site) : Finset ↥D :=
  Finset.univ.filter fun i => (latticeRadius (i.val - x) : ℝ) ≤ l * s

variable (B T : Finset ↥D)

/-- Model posterior before reading the patch. -/
def outerPrior : Space D → State D → ℝ :=
  posterior (prior ν D) (fun ω => select B 0 (signal D b ω))

/-- Physical exterior law with the additional arbitrary mask T. -/
def outerLaw : Measure (Space D) :=
  Local.reportLaw (prior ν D) (fun ω => select B 0 (select T (signal D b ω) 0))

def innerSignal : State D → Space D := fun ω => select B (signal D b ω) 0

def innerDirection (u : Site → Point 2) : State D → Space D :=
  fun ω => select B (direction D b u 0 ω) 0

/-- The differentiated local spin tensors at one velocity and mask. -/
def PatchBound (u : Site → Point 2) (C : ℝ) : Prop :=
  CoefficientBound (outerLaw ν D b B T) (outerPrior ν D b B)
    (innerSignal D b B) (innerDirection D b B u) C

end StressTensor.Affine.Norm
end
