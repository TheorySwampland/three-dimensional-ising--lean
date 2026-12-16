module

public import UniqueCFT.Lattice.Report.Lift.Stay
public import UniqueCFT.Lattice.Report.Lift.Press
public import UniqueCFT.Lattice.Report.Lift.Iterate

/-! The actual magnetic tangent carries a unique admissible
self-similar recording kernel for the selected calibrated step.
The calibration is evaluated at the kernel's own encoded state. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter MeasureTheory QFTModel.Ising3D Radial
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {μ : FieldLaw} {n : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {Δ : ℝ} {good : ℕ → Prop}
    {K H U V : Kernel P.menu.A} {d : ℝ}

theorem Within.congr (h : Within P μ K H d)
    (hu : K =ᵐ[μ.toMeasure] U) (hv : H =ᵐ[μ.toMeasure] V) : Within P μ U V d := by
  constructor
  · apply le_trans _ h.mark
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [hu,hv] with X h₁ h₂
    simp only [h₁,h₂]
  intro b
  apply le_trans _ (h.mass b)
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [hu,hv] with X h₁ h₂
  simp only [h₁,h₂]

namespace Sound

variable (h : Sound D μ Δ good)

include h

theorem exists_fixed :
    ∃ K, Eligible P D.slot μ K ∧ Fixed P D.slot μ n D.positive Δ K ∧
      step D μ Δ K =ᵐ[μ.toMeasure] K :=
  h.exists_fixed_of_contract h.contract h.stay

theorem fixed_unique (hk : Eligible P D.slot μ K) (hu : Eligible P D.slot μ U)
    (hK : step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hU : step D μ Δ U =ᵐ[μ.toMeasure] U) : K =ᵐ[μ.toMeasure] U := by
  have hd (j : ℕ) : Within P μ K U (Restart.error j) := by
    induction j with
    | zero =>
      rw [Restart.error,pow_zero,mul_one]
      exact Within.two _ _ _ _
    | succ j ih =>
      rw [Restart.error_succ]
      exact (h.contract hk hu ih (Restart.error_pos _).le).congr hK hU
  exact (Within.limit (F := fun _ => K) (G := fun _ => U) hd Restart.error_limit
    (fun _ => hk.support) (fun _ => hu.support) (.of_forall fun _ _ => tendsto_const_nhds)
    (.of_forall fun _ _ => tendsto_const_nhds)).equal hk.support hu.support

end Sound
end UniqueCFT.Report.Lift
end
