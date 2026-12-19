module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Span.Casimir
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Turn.Main
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Bracket.Main

/-! The three infinitesimal plane rotations act on the span of any
covariant family. An energy below spin plus one excludes the whole
family on the spin-even subspace. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open UniqueCFT.Radial StressTensor.Unitarity
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {n : ℕ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {T : Index n → Space μ}

private theorem plane_generator (ht : Covariant hμ T) {i j : Fin 3} (hij : i < j) :
    ∃ L : componentSpan T →ₗ[ℝ] componentSpan T,
      (∀ x : componentSpan T, HasDerivAt (fun t => turn hμ i j (t/2) x.val) (L x).val 0) ∧
      (∀ x y, ⟪L x, y⟫ = -⟪x, L y⟫) ∧
      ∀ v, L (component T v) = action i j (component T) v := by
  refine span_generator T (fun t => turn hμ i j (t/2))
    (by intro x; rw [zero_div, turn_zero]) (action i j (component T)) ?_
  intro v
  have hd : (action i j (component T) v).val = action i j T v :=
    action_map (componentSpan T).subtype i j (component T) v
  rw [hd]
  simp_rw [ht i j hij]
  exact rotate_deriv hij T v

/-- The Lie algebra action and its three physical velocities are
determined by proper rotation covariance alone. -/
theorem span_angular (ht : Covariant hμ T) :
    ∃ A : Angular (componentSpan T), Acts A (component T) ∧
      (∀ x : componentSpan T, HasDerivAt (fun t => turn hμ 0 1 (t/2) x.val) (A.X x).val 0) ∧
      (∀ x : componentSpan T, HasDerivAt (fun t => turn hμ 0 2 (t/2) x.val) (A.Y x).val 0) ∧
      (∀ x : componentSpan T, HasDerivAt (fun t => turn hμ 1 2 (t/2) x.val) (A.Z x).val 0) := by
  obtain ⟨X, hX, hsX, hx⟩ := plane_generator hμ ht (by decide : (0 : Fin 3) < 1)
  obtain ⟨Y, hY, hsY, hy⟩ := plane_generator hμ ht (by decide : (0 : Fin 3) < 2)
  obtain ⟨Z, hZ, hsZ, hz⟩ := plane_generator hμ ht (by decide : (1 : Fin 3) < 2)
  refine ⟨⟨X, Y, Z, ?_, ?_, ?_, hsX, hsY, hsZ⟩, ⟨hx, hy, hz⟩, hX, hY, hZ⟩
  · refine component_ext T (X.comp Y - Y.comp X) Z ?_
    intro v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, hx, hy, hz, action_map]
    exact action_XY (component T) v
  · refine component_ext T (Y.comp Z - Z.comp Y) X ?_
    intro v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, hx, hy, hz, action_map]
    exact action_YZ (component T) v
  · refine component_ext T (Z.comp X - X.comp Z) Y ?_
    intro v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, hx, hy, hz, action_map]
    exact action_ZX (component T) v

/-- The tensor rank n and the positive spin m are independent. -/
theorem rank_zero (ht : Covariant hμ T) {m : ℕ} (hm : 1 ≤ m)
    {d : ℝ} (hd : d < (m : ℝ) + 1) (he : ∀ v, UniqueCFT.Radial.Even hμ (T v))
    (hx : ∀ v, Mode hcf.1 d (T v))
    (hc : ∀ v, casimir T v = ((m : ℝ) * (m + 1)) • T v) (v : Index n) : T v = 0 := by
  obtain ⟨A, ha, hX, _⟩ := span_angular hμ ht
  exact congrArg Subtype.val (casimir_exclusion hμ hcf A hX hm hd (span_even hμ he)
    (span_mode hcf.1 hx) (span_casimir ha hc) (component T v))

end StressTensor.IsingIII.RadialSpin.Odd.Rank
end
