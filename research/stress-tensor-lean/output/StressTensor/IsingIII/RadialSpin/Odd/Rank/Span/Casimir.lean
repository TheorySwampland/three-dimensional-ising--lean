module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Span.Generator
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Bracket.Map
public import StressTensor.IsingIII.RadialSpin.Odd.Maximum.Main

/-! Passage from the tensor Casimir equation on the given family to
the angular Casimir equation on its entire component span. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open UniqueCFT.Radial StressTensor.Unitarity
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem Acts.casimir_eq {T : Index n → E} {A : Angular E} (ha : Acts A T) (v : Index n) :
    A.C (T v) = casimir T v := by
  simp only [Angular.C, ha.x, ha.y, ha.z, action_map, casimir]

theorem span_casimir {T : Index n → E} {A : Angular (componentSpan T)}
    (ha : Acts A (component T)) {c : ℝ} (hc : ∀ v, casimir T v = c • T v)
    (x : componentSpan T) : A.C x = c • x := by
  refine component_ext T (-(A.X.comp A.X) - A.Y.comp A.Y - A.Z.comp A.Z)
    (c • LinearMap.id) ?_ x
  intro v
  change A.C (component T v) = c • component T v
  rw [ha.casimir_eq]
  apply (componentSpan T).subtype_injective
  simp only [casimir, map_sub, map_neg, action_map, map_smul]
  exact hc v

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} {T : Index n → Space μ}

theorem span_even (hμ : IsSubsequentialScalingLimit ν p a μ)
    (he : ∀ v, UniqueCFT.Radial.Even hμ (T v)) (x : componentSpan T) :
    UniqueCFT.Radial.Even hμ x.val := by
  refine component_induction T (fun y => spin hμ y.val = y.val) he ?_ ?_ ?_ x
  · exact map_zero _
  · intro y z hy hz
    rw [Submodule.coe_add, map_add, hy, hz]
  · intro r y hy
    rw [Submodule.coe_smul, map_smul, hy]

theorem span_mode (hs : IsScaleCovariant μ Δ) (hx : ∀ v, Mode hs d (T v))
    (x : componentSpan T) : Mode hs d x.val := by
  refine component_induction T (fun y => Mode hs d y.val) hx ?_ ?_ ?_ x
  · intro t ht
    rw [Submodule.coe_zero, map_zero, smul_zero]
  · intro y z hy hz t ht
    rw [Submodule.coe_add, map_add, hy t ht, hz t ht, smul_add]
  · intro r y hy t ht
    rw [Submodule.coe_smul, map_smul, hy t ht, smul_comm r]

end StressTensor.IsingIII.RadialSpin.Odd.Rank
end
