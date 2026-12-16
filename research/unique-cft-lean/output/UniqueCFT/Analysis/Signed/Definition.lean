module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable

/-!
# A first-moment bound on a matrix of correlations

The two sigma algebras need not be complete in the ambient measure.
Observables are only required to agree almost everywhere with a local
version. Ordinary covariance is written out to retain L¹ inputs.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Signed

open MeasureTheory

variable {Ω : Type*} {m n : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]

/-- First absolute moment. -/
def size (P : Measure Ω) (f : Ω → ℝ) := ∫ x, |f x| ∂P

/-- Bilinear covariance under the given probability measure. -/
def cov (P : Measure Ω) (f g : Ω → ℝ) :=
  (∫ x, f x * g x ∂P) - (∫ x, f x ∂P) * (∫ x, g x ∂P)

def Pair (P : Measure Ω) (C : ℝ) (F H : Ω → ℝ) : Prop :=
  |cov P F H| ≤ C * size P F * size P H

def Minor (P : Measure Ω) (D : ℝ) (F G H J : Ω → ℝ) : Prop :=
  |cov P F H * cov P G J - cov P F J * cov P G H| ≤
    D * size P F * size P G * size P H * size P J

section

variable {X : Type*} [mX : MeasurableSpace X]

/-- Locality and first absolute moment, with null sets taken in the
original full probability space. -/
structure Reading (P : Measure X) (m : MeasurableSpace X) (F : X → ℝ) : Prop where
  measurable : AEStronglyMeasurable[m] F P
  integrable : Integrable F P

/-- The two estimates include integrability of every mixed product. -/
structure Estimate (P : Measure X) (m n : MeasurableSpace X) (C D : ℝ) : Prop where
  pair : ∀ {F H}, @Reading X mX P m F → @Reading X mX P n H →
    Integrable (fun x => F x * H x) P ∧ @Pair X mX P C F H
  det : ∀ {F G H J}, @Reading X mX P m F → @Reading X mX P m G →
    @Reading X mX P n H → @Reading X mX P n J → @Minor X mX P D F G H J

end

variable {P : Measure Ω} {F G H J : Ω → ℝ} {C D : ℝ}

theorem size_nonneg (P : Measure Ω) (F : Ω → ℝ) : 0 ≤ size P F :=
  integral_nonneg (fun _ => abs_nonneg _)

theorem cov_of_centered (h : (∫ x, F x ∂P) = 0) (H : Ω → ℝ) :
    cov P F H = ∫ x, F x * H x ∂P := by rw [cov, h, zero_mul, sub_zero]

/-- Only the two inner observables have to be centered. -/
theorem Estimate.centered (h : Estimate P m n C D)
    (hf : Reading P m F) (hg : Reading P m G)
    (hh : Reading P n H) (hj : Reading P n J)
    (hF : (∫ x, F x ∂P) = 0) (hG : (∫ x, G x ∂P) = 0) :
    |(∫ x, F x * H x ∂P) * (∫ x, G x * J x ∂P) -
      (∫ x, F x * J x ∂P) * (∫ x, G x * H x ∂P)| ≤
      D * size P F * size P G * size P H * size P J := by
  have he := h.det hf hg hh hj
  rwa [Minor, cov_of_centered hF, cov_of_centered hF, cov_of_centered hG,
    cov_of_centered hG] at he

end UniqueCFT.Signed

end
