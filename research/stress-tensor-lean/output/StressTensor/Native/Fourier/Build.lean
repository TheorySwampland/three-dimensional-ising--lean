module

public import StressTensor.Native.Fourier.Symmetry

/-! The reflection hypothesis is allowed to be checked on any family
dense enough to determine the action on the sphere. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Fourier

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open MeasureTheory UniqueCFT.Coupling UniqueCFT.Transfer
open scoped Topology RealInnerProductSpace

variable {μ : FieldLaw} {V : Set (Point 2)}
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {Δ : ℝ} {E : ExteriorForm μ} {l : Values}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)

structure Symmetry (l : Values) : Prop where
  even : ∀ A f, l A true f = 0
  symmetric : ∀ A b f, l A.transpose b f = l A b f
  trace : ∀ b f, l 1 b f = 0

def rescale (c : ℝ) (l : Values) : Values :=
  fun A b f => l A b (scaled c f)

theorem Linear.rescale (h : Linear l) (c : ℝ) : Linear (rescale c l) :=
  ⟨fun A B b _ => h.add A B b _, fun d A b _ => h.smul d A b _⟩

theorem Symmetry.rescale (h : Symmetry l) (c : ℝ) : Symmetry (rescale c l) :=
  ⟨fun A _ => h.even A _, fun A b _ => h.symmetric A b _, fun b _ => h.trace b _⟩

theorem Equivariant.rescale {y : Point 2} (h : Equivariant l y) (c : ℝ) :
    Equivariant (rescale c l) y := by
  intro A b f
  rw [Fourier.rescale, Fourier.rescale, h, reflected_scaled]

include hcf in
theorem mirror_of_sphere {y : Point 2} (h : ∀ A,
    E.W (transform (householder y) A) = reflect hμ y (E.W A)) (A : Tensor) (G : Outer μ) :
    E.eval (transform (householder y) A) G = E.eval A (outerReflect hμ y G) := by
  rw [← E.W_outer hμ hcf, ← E.W_outer hμ hcf, h, reflect_val,
    ← (reflectLp hμ y).inner_map_map (reflectLp hμ y (E.W A).val) _, reflectLp_twice]
  rfl

/-- This version needs only the sphere equivariance, allowing a
separate density argument on the lattice group of admissible axes. -/
def Matches.shape (h : Matches E l) (hs : Symmetry l)
    (hm : ∀ y A, E.W (transform (householder y) A) = reflect hμ y (E.W A)) : Shape hμ where
  toExteriorForm := E
  spinFlip := h.spin hμ hs.even
  mirror y := mirror_of_sphere hμ hcf (hm y)
  symmetric := fun A G => DFunLike.congr_fun (h.sigma hs.symmetric A) G
  traceless := fun G => DFunLike.congr_fun (h.trace hs.trace) G

theorem exists_shape (hlin : Linear l) (hs : Symmetry l) (hm : ∀ y, Equivariant l y)
    (h : ∀ A, ∃ x : Ambient μ, x ∈ localSpace μ (inside 1) ∧ Represents (l A) x) :
    ∃ U : Shape hμ, Matches U.toExteriorForm l := by
  obtain ⟨E,he⟩ := exists_form hlin h
  exact ⟨⟨E,he.spin hμ hs.even,fun y => he.mirror hμ (hm y),
    fun A G => DFunLike.congr_fun (he.sigma hs.symmetric A) G,
    fun G => DFunLike.congr_fun (he.trace hs.trace) G⟩,he⟩

end StressTensor.Native.Fourier
end
