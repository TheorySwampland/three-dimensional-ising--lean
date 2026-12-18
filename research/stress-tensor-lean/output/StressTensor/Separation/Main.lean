module

public import StressTensor.Separation.Induction
public import StressTensor.Separation.Orbit
public import StressTensor.Cone.Fusion
public import StressTensor.Mirror.Analytic

/-! Independent magnetic endpoints in the two-mirror chamber. The only
vanishing input is for same-orbit pairs in a nonempty open window.
The energy-three endpoint states need no symmetry assumption here. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {x y m : Space μ}

theorem elementary_matrix (hΔ : 0 < Δ) (hx : Mode hcf.1 3 x) (hy : Mode hcf.1 3 y)
    (hm : Mode hcf.1 Δ m) (hi : ∀ v, reflect hμ v m = m) :
    Elementary Δ (‖m‖^2) (levels hμ hcf)
      (Shear.Element.matrix hμ hcf.1 x y m) {z | Chamber z} := by
  intro l hn hl _ D hD ha
  have hw : Window D := fun _ hz => hD hz
  refine ⟨?_,Mirror.analytic hμ hcf hx hy hm hw ha,?_,
    Cone.fusion hμ hcf hΔ hx hy hm hi hn hl hw ha⟩
  · intro u v he
    exact Shear.Element.symmetric hμ hcf.1 x y m (he.append_left _)
  intro i j hi' hj hij z hz w
  exact orbit_expansion hμ hcf hx hy hm hi (hw z hz) (ha z hz) hi' hj hij w

/-- Separation of every pair in every product, including the identity
pairing. This is the implication (1) to (2) of the two-mirror argument. -/
theorem separated_matrix (hΔ : 0 < Δ) (hx : Mode hcf.1 3 x) (hy : Mode hcf.1 3 y)
    (hm : Mode hcf.1 Δ m) (hi : ∀ v, reflect hμ v m = m) (hm0 : m ≠ 0)
    {X : Set (Point 2)} (ho : IsOpen X) (hw : Window X) (hn : X.Nonempty)
    (hp : pairs (Shear.Element.matrix hμ hcf.1 x y m) X) :
    separated (Shear.Element.matrix hμ hcf.1 x y m) :=
  separate (Elementary.stable (elementary_matrix hμ hcf hΔ hx hy hm hi) (fun _ hz => hz))
    hΔ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hm0)) ho hw hn hp

end StressTensor.Separation
end
