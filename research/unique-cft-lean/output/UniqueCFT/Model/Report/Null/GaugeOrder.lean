module

public import UniqueCFT.Model.Report.Null.DifferenceOrder

/-! The low-mode kernel gains any prescribed power in each spatial
seminorm. This is the real starting point for the finite-ring lift. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Weight Space)
open Resampling
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {R Δ : ℝ} {K : Kernel P.menu.A}
    {w : Weight} {a : P.menu.A} {u : Space P.menu.A}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]

theorem gauge_order (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hcf : IsConformalField μ Δ) (hL : Local K R) (hr : R < 1/2)
    (hl : Lawful (table μ hL) (kernel w u) a) (hu : u ∈ P.states w a) (d s : ℕ)
    (f : ↥(localized P.menu.A))
    (hz : ∀ e ∈ Set.Icc (0:ℝ) ↑(d+s), radialRead hμ hcf hL hr a e f = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, (1+(k:ℝ))^d * gauge s (base w a u k f) ≤ C := by
  obtain ⟨_,t,_,h⟩ := real_regular w a u
  obtain ⟨D,hD,hd⟩ := h.weighted d s
  obtain ⟨C,hc⟩ := resample_finite hμ hcf hL hr hl f (d+s) hz
  let B := 2^(s+1)*|C| + D * gauge (t+d+s) f
  have hB : 0 ≤ B := add_nonneg (by positivity) (mul_nonneg hD (apply_nonneg _ _))
  refine ⟨B,hB,fun k => ?_⟩
  have hu' : 0 < (1+(k:ℝ))^(d+s) := by positivity
  have hb (x) : |action (realRow w a u) k f.val x| ≤ |C| / (1+(k:ℝ))^(d+s) := by
    change |(base w a u k f).val x| ≤ _
    rw [base_eval w a u hu]
    exact (le_div_iff₀' hu').mpr ((hc k x).trans (le_abs_self _))
  rw [←le_div_iff₀' (by positivity)]
  refine gauge_le _ _ (by positivity) fun z => ?_
  rw [le_div_iff₀' (by positivity)]
  have hh := hd k f _ (by positivity) hb z
  rw [mul_div_cancel₀ _ hu'.ne'] at hh
  exact hh

end UniqueCFT.Report.Null
end
