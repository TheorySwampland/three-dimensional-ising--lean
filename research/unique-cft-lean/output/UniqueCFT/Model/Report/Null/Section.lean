module

public import UniqueCFT.Model.Report.Null.BaseMode
public import UniqueCFT.Model.Report.Projection.Rapid

/-! Actual unit-radius marks on the table are posterior predictions
of the corresponding unit-sphere vectors. The real section uses just
one nonzero layer of the magnetic series. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Radial (level representative predict predict_apply predict_smul Ambient)

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {R Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    {P : Protocol ν p} {K : Kernel P.menu.A} (hL : Local K R) (h : Realized P μ K)

def radialSection (d : ℝ) : level hcf.1 d →ₗ[ℝ] ↥(localized P.menu.A) :=
  (predict hL h).comp (representative hμ hcf d)

theorem radialSection_apply (d : ℝ) (w : level hcf.1 d) (x : Site → P.menu.A) :
    (radialSection hμ hcf hL h d w).val x = Projection.posterior μ K w.val.val x := by
  rw [radialSection,LinearMap.comp_apply,predict_apply]
  change (∑' i : ℕ, Projection.posterior μ K ((Pi.single (0:ℕ) w.val.val : ℕ → Ambient μ) i) x) = _
  rw [tsum_eq_single (0:ℕ),Pi.single_eq_same]
  intro i hi
  rw [Pi.single_eq_of_ne hi]
  have he := predict_smul hL h 0 (representative hμ hcf d w) i x
  rw [zero_smul,zero_mul] at he
  exact he

end UniqueCFT.Report.Null
end
