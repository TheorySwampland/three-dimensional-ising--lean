module

public import UniqueCFT.Model.Report.Null.LeadingGap
public import UniqueCFT.Model.Report.Null.LevelLower
public import UniqueCFT.Lattice.Report.Null.ConstantFiber
import Mathlib.Tactic.Ring

/-! Translation resonance is excluded on all levels up to dimension
three after adjoining the constant reading to the invisible space.
This includes the second difference at a possible level two. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Radial (level central)
open _root_.UniqueCFT.Report.Radial (Step Weight)
open scoped Classical Topology TensorProduct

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
    {A : Type} [CommRing A] [Algebra ℝ A] {B : Base A}
    (Q : System B ((realMode hμ hcf h hs hk hf hL hr hn d).scalar A))

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

theorem realMode_shift_level (d : ℝ) (k : ℕ) :
    (n:A)^k * ((realMode hμ hcf h hs hk hf hL hr hn d).scalar A).value =
      algebraMap ℝ A (realMode hμ hcf h hs hk hf hL hr hn (d-k)).value := by
  change (n:A)^k * algebraMap ℝ A (realMode hμ hcf h hs hk hf hL hr hn d).value = _
  rw [realMode_value,realMode_value,
    show -Real.log (n:ℝ)*(d-(k:ℝ)) = (k:ℝ)*Real.log n + -Real.log n*d by ring,
    Real.exp_add,Real.exp_natCast_mul,Real.exp_log (by positivity : 0 < (n:ℝ)),
    map_mul,map_pow,map_natCast]

theorem lower_noLeading {V : Type} [AddCommGroup V] [Module A V]
    {ι : P.menu.A → P.menu.A}
    (hi : ∀ᵐ X ∂μ.toMeasure, ∀ b, (K (central.sample X)).mass (ι b) = (K X).mass b)
    (hd : d ≤ 3) (k : ℕ) (hk' : 0 < k) :
    NoLeading B (withConstants (LinearMap.range Q.σ) (Arc.unit A P.menu.A)) Q.R
      (LinearMap.baseChange A (tableSpin P.menu.flip)) (LinearMap.baseChange A (tableInvert ι))
      ((n:A)^k*((realMode hμ hcf h hs hk hf hL hr hn d).scalar A).value) k V := by
  by_cases hx : k = 2 ∧ d = 2
  · obtain ⟨rfl,rfl⟩ := hx
    refine Q.noLeading_constant (realMode hμ hcf h hs hk hf hL hr hn 0)
      (realMode_transfer hμ hcf h hs hk hf hL hr hn _ _)
      (realMode_embedding hμ hcf h hs hk hf hL hr hn _ _) ?_ ?_
    · have hh := realMode_shift_level hμ hcf h hs hk hf hL hr hn (A := A) 2 2
      rw [show (2:ℝ) - ((2:ℕ):ℝ) = 0 by norm_num] at hh
      exact hh
    intro y
    rw [realMode_spin hμ hcf h hs hk hf hL hr hn,← map_add,realMode_section]
    simpa only [LinearMap.add_apply,one_apply_eq_self] using
      section_spin_constant hμ hcf hL h.realized y
  exact (Q.noLeading (realMode hμ hcf h hs hk hf hL hr hn (d-(k:ℝ)))
    (realMode_transfer hμ hcf h hs hk hf hL hr hn _ _)
    (realMode_embedding hμ hcf h hs hk hf hL hr hn _ _)
    (realMode_shift_level hμ hcf h hs hk hf hL hr hn d k)
    (realMode_spin hμ hcf h hs hk hf hL hr hn _)
    (realMode_invert hμ hcf h hs hk hf hL hr hn hi _)
    (level_parity_lower hμ hcf hk' hd (fun hk hd => hx ⟨hk,hd⟩))).withConstants
      (P := Q) (Arc.unit A P.menu.A)

end UniqueCFT.Report.Null
end
