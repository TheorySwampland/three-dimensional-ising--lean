module

public import UniqueCFT.Model.Report.Null.Vacuum
public import UniqueCFT.Model.Report.Null.RealMode

/-! The constant field lies on level zero and predicts the constant
letter reading, with exactly the unit normalization. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory Filter Lift
open _root_.UniqueCFT.Radial (level vacuum S S_symmetric mean_vacuum mean_S mem_level_iff)
open scoped Classical RealInnerProductSpace Topology

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {R Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    {P : Protocol ν p} {K : Kernel P.menu.A} (hL : Local K R) (h : Realized P μ K)

include hμ in
theorem vacuum_mem : vacuum μ ∈ level hcf.1 0 := by
  refine (mem_level_iff hμ hcf).mpr ?_
  intro t _
  rw [mul_zero,Real.exp_zero,one_smul]
  apply ext_inner_right ℝ
  intro y
  rw [S_symmetric hμ hcf,real_inner_comm,← mean_vacuum,mean_S,mean_vacuum,real_inner_comm]

theorem section_unit :
    ∃ y, radialSection hμ hcf hL h 0 y = Arc.one P.menu.A := by
  let y : level hcf.1 0 := ⟨vacuum μ,vacuum_mem hμ hcf⟩
  refine ⟨y,Subtype.ext (funext fun z => ?_)⟩
  rw [radialSection_apply,Projection.posterior]
  change _ = (1:ℝ)
  have hm (k : ℕ) : Projection.mean μ K (box k) z y.val.val = 1 := by
    have hi : (∫ X, y.val.val X * Lift.record K (box k) z X ∂μ.toMeasure) =
        ∫ X, Lift.record K (box k) z X ∂μ.toMeasure := by
      refine integral_congr_ae ?_
      have hv : ∀ᵐ X ∂μ.toMeasure, y.val.val X = 1 := Lp.coeFn_const 2 μ.toMeasure (1:ℝ)
      filter_upwards [hv] with X hx
      rw [hx,one_mul]
    rw [Projection.mean,hi]
    exact div_self (Projection.mass_pos hL μ (box k) z).ne'
  simp_rw [hm]
  exact tendsto_const_nhds.limUnder_eq

end UniqueCFT.Report.Null
end
