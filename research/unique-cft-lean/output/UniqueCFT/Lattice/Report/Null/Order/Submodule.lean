module

public import UniqueCFT.Lattice.Report.Null.Order.Spectrum

/-! The finite-packet estimate for mode spaces presented as
submodules of a common real vector space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Truncation

open QFTModel.Ising3D Radial Resampling
open scoped Classical TensorProduct

variable {Y A Z : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    [AddCommGroup Z] [Module ℝ Z] {B : Base A}
    (H : ℝ → Submodule ℝ Z) (hH : ∀ e, FiniteDimensional ℝ (H e))
    (m : ∀ e, ↥(localized Y) →ₗ[ℝ] H e) (U : ∀ e, H e →ₗ[ℝ] ↥(localized Y))
    (L : ∀ e, Bundle A Y →ₗ[A] A ⊗[ℝ] ↥(H e))

include hH in
theorem submodule_improves
    (hb : ∀ e, B.Small 1 (L e - (m e).baseChange A))
    (hl : let _ := localTopology Y; ∀ e, ScalarRead (A := A)
      (E := ↥(localized Y)) (H := ↥(H e)) (L e))
    (hd : ∀ e y, m e (U e y) = y) (hu : ∀ e f, e ≠ f → ∀ y, m e (U f y) = 0)
    (w : Weight) (a : Y) (u : Space Y)
    (hp : ∀ d p : ℕ, ∃ F : Finset ℝ, (∀ e ∈ F, e ∈ Set.Icc (0:ℝ) ↑(d+p)) ∧
      ∀ f ∈ lowSpace (H := fun e => ↥(H e)) m F, ∃ C : ℝ, 0 ≤ C ∧
        ∀ j : ℕ, (1+(j:ℝ))^d * gauge p (base w a u j f) ≤ C) :
    Improves B (fun D : ℕ => {x | ∀ e ∈ Set.Icc (0:ℝ) D, L e x = 0}) (base w a u) := by
  let _ : ∀ e, FiniteDimensional ℝ (H e) := hH
  exact packet_improves (H := fun e => ↥(H e)) (B := B) m U L hb hl hd hu w a u hp

end UniqueCFT.Report.Null.Truncation
end
