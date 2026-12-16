module

public import UniqueCFT.Model.Report.Null.Vacuum
public import UniqueCFT.Model.Report.Null.LeadingGap
public import UniqueCFT.Lattice.Report.Null.LowRead

/-! The two nonresonance tests for the remote error. The vacuum
coefficient uses the normalized stationary functional. The higher
gaps follow from the real physical spectrum coefficient by coefficient. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Radial (level central mem_level_iff)
open _root_.UniqueCFT.Report.Radial (Step Weight)
open scoped Classical TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ d : ℝ} {good : ℕ → Prop}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hL : Local K R) (hr : R < 1/2) (hn : 1 < n)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {B : Base A}
    {Q : System B ((realMode hμ hcf h hs hk hf hL hr hn d).scalar A)}
    (m : Marker Q)
    (hm : ∀ y, m.L (((realMode hμ hcf h hs hk hf hL hr hn d).scalar A).U y) = y)
    (hS : QuotientSymmetry Q ((tableSpin P.menu.flip).baseChange A))
    {Z : A ⊗[ℝ] ↥(localized P.menu.A)}
    (hz : (tableSpin P.menu.flip).baseChange A Z = Z)

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

include hm hS hz

theorem low_even (hd : d ≤ 1) (ℓ : A ⊗[ℝ] ↥(localized P.menu.A) →ₗ[A] A)
    (hunit : ℓ (Arc.unit A P.menu.A) = 1)
    (hℓ : ∀ x, ℓ (Q.R x) = ℓ x) (hσ : ∀ n, ℓ (Q.σ n) = 0)
    (hz' : ℓ Z = 0) : m.L Z = 0 := by
  have he := m.coefficient_even hm hS (realMode_spin hμ hcf h hs hk hf hL hr hn d) hz
  rcases lt_trichotomy d 0 with hneg | rfl | hpos
  · exact coefficient_ext (A := A) (S := ↥(level hcf.1 d)) (m.L Z)
      (fun _ => negative_level hμ hcf hneg _)
  · refine m.centered_zero hm ?_ ℓ hℓ hσ (Arc.one _) hunit hz' (fun l => ?_)
    · rw [realMode_value,mul_zero,Real.exp_zero]
    rw [realMode_section]
    exact section_zero_even hμ hcf hL h.realized _ (he l)
  refine coefficient_ext (A := A) (S := ↥(level hcf.1 d)) (m.L Z) ?_
  intro l
  let y := coefficient (S := ↥(level hcf.1 d)) l (m.L Z)
  have hy : _root_.UniqueCFT.Radial.Even hμ y.val := congrArg Subtype.val (he l)
  exact Subtype.ext (((mem_level_iff hμ hcf).mp y.property).even_zero hμ hpos hd hy)

theorem low_odd (hd : d ≤ 2) {ι : P.menu.A → P.menu.A}
    (hi : ∀ᵐ X ∂μ.toMeasure, ∀ b, (K (central.sample X)).mass (ι b) = (K X).mass b)
    (hI : QuotientSymmetry Q ((tableInvert ι).baseChange A))
    (ho : (tableInvert ι).baseChange A Z = -Z) : m.L Z = 0 := by
  have he := m.coefficient_even hm hS (realMode_spin hμ hcf h hs hk hf hL hr hn d) hz
  have hi' := m.coefficient_odd hm hI (realMode_invert hμ hcf h hs hk hf hL hr hn hi d) ho
  refine coefficient_ext (A := A) (S := ↥(level hcf.1 d)) (m.L Z) ?_
  intro l
  let y := coefficient (S := ↥(level hcf.1 d)) l (m.L Z)
  have hy : _root_.UniqueCFT.Radial.Even hμ y.val := congrArg Subtype.val (he l)
  have hi'' : _root_.UniqueCFT.Radial.InversionOdd hμ y.val := congrArg Subtype.val (hi' l)
  exact Subtype.ext (((mem_level_iff hμ hcf).mp y.property).even_odd_zero hμ hd hy hi'')

end UniqueCFT.Report.Null
end
