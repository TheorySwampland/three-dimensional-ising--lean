module

public import UniqueCFT.Model.Report.Null.RealMode
public import UniqueCFT.Model.Report.Null.LevelGap
public import UniqueCFT.Model.Report.Null.PosteriorParity
public import UniqueCFT.Lattice.Report.Null.LeadingFiber
public import UniqueCFT.Lattice.Report.Null.Parity
public import UniqueCFT.Lattice.Report.Null.Scalar
import Mathlib.Tactic.Ring

/-! Exclusion of every positive translation order for the multiplier
at energy three. The same finite-ring transfer and invisible lifting
are tested against the physical reduced inverse at level 3-k. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Radial (level central)
open _root_.UniqueCFT.Report.Radial (Step Weight)
open scoped Classical Topology TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hL : Local K R) (hr : R < 1/2) (hn : 1 < n)
    {A : Type} [CommRing A] [Algebra ℝ A] {B : Base A}
    (Q : System B ((realMode hμ hcf h hs hk hf hL hr hn 3).scalar A))

private theorem scalar_shift (n k : ℕ) (hn : 1 < n) :
    (n:A)^k * algebraMap ℝ A (Real.exp (-Real.log (n:ℝ)*3)) =
      algebraMap ℝ A (Real.exp (-Real.log (n:ℝ)*(3-(k:ℝ)))) := by
  rw [show -Real.log (n:ℝ)*(3-(k:ℝ)) = (k:ℝ)*Real.log n + -Real.log n*3 by ring,
    Real.exp_add,Real.exp_natCast_mul,Real.exp_log (by positivity : 0 < (n:ℝ)),
    map_mul,map_pow,map_natCast]

theorem realMode_transfer (d e : ℝ) :
    (realMode hμ hcf h hs hk hf hL hr hn d).r = (realMode hμ hcf h hs hk hf hL hr hn e).r := by
  trans coarse (stationary_input hs hk hf)
  · rfl
  · rfl

theorem realMode_embedding (d e : ℝ) :
    (realMode hμ hcf h hs hk hf hL hr hn d).incl = (realMode hμ hcf h hs hk hf hL hr hn e).incl := by
  trans (rapidNull (kernel w (encoded P μ K w a)) a).subtype
  · rfl
  · rfl

theorem realMode_spin (d : ℝ) :
    ∀ y, tableSpin P.menu.flip ((realMode hμ hcf h hs hk hf hL hr hn d).U y) =
      (realMode hμ hcf h hs hk hf hL hr hn d).U (levelSpin hμ hcf d y) := by
  rw [realMode_section]
  exact section_spin hμ hcf hL h.realized h.flip d

theorem realMode_invert {ι : P.menu.A → P.menu.A}
    (hi : ∀ᵐ X ∂μ.toMeasure, ∀ b, (K (central.sample X)).mass (ι b) = (K X).mass b) (d : ℝ) :
    ∀ y, tableInvert ι ((realMode hμ hcf h hs hk hf hL hr hn d).U y) =
      (realMode hμ hcf h hs hk hf hL hr hn d).U (levelInvert hμ hcf d y) := by
  rw [realMode_section]
  exact section_invert hμ hcf hL h.realized hi d

theorem realMode_shift (k : ℕ) :
    (n:A)^k * ((realMode hμ hcf h hs hk hf hL hr hn 3).scalar A).value =
      algebraMap ℝ A (realMode hμ hcf h hs hk hf hL hr hn (3-(k:ℝ))).value := by
  change (n:A)^k * algebraMap ℝ A (realMode hμ hcf h hs hk hf hL hr hn 3).value = _
  rw [realMode_value,realMode_value]
  exact scalar_shift n k hn

set_option synthInstance.maxHeartbeats 120000 in
theorem physical_noLeading {V : Type} [AddCommGroup V] [Module A V]
    {ι : P.menu.A → P.menu.A}
    (hi : ∀ᵐ X ∂μ.toMeasure, ∀ b, (K (central.sample X)).mass (ι b) = (K X).mass b)
    (k : ℕ) (hk' : 0 < k) :
    NoLeading B (LinearMap.range Q.σ) Q.R (LinearMap.baseChange A (tableSpin P.menu.flip))
      (LinearMap.baseChange A (tableInvert ι))
      ((n:A)^k*((realMode hμ hcf h hs hk hf hL hr hn 3).scalar A).value) k V :=
  Q.noLeading (realMode hμ hcf h hs hk hf hL hr hn (3-(k:ℝ)))
    (realMode_transfer hμ hcf h hs hk hf hL hr hn _ _)
    (realMode_embedding hμ hcf h hs hk hf hL hr hn _ _)
    (realMode_shift hμ hcf h hs hk hf hL hr hn k)
    (realMode_spin hμ hcf h hs hk hf hL hr hn _)
    (realMode_invert hμ hcf h hs hk hf hL hr hn hi _)
    (level_parity hμ hcf hk' rfl)

end UniqueCFT.Report.Null
end
