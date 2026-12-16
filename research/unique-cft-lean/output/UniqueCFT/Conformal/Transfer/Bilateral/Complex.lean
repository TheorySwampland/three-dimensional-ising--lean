module

public import UniqueCFT.Conformal.Transfer.Bilateral.Coordinate
public import UniqueCFT.Conformal.Transfer.Bilateral.Real
import Mathlib.Tactic.Linarith

/-! Bilateral replacement of an arbitrary local plane operator in the
same field law. The kernel is chosen before either exterior observation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open MeasureTheory Metric Entropy Entropy.Kosaki Entropy.Planar
open Coupling (globalGerm localField)
open UniqueCFT.Transfer (proxyBall farAbove)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Bilateral

theorem exists_bilateral_proxy (ν : CriticalState) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
        (_hμ : IsSubsequentialScalingLimit ν p a μ) (D : Records μ) (o : ℂ) {r : ℝ}, 0 < r →
      ∀ T ∈ D.net (ball o r),
      ∃ w ∈ lpMeas ℂ ℂ (localField (proxyBall o r)) 2 μ.toMeasure,
        ‖w‖ ≤ C * (‖T‖ + 1) ∧ Insertion (farAbove o r) T w := by
  obtain ⟨C,hC,H⟩ := real_bilateral_bound ν
  refine ⟨C + C,by linarith only [hC],?_⟩
  intro p a μ hμ D o r hr T hT
  obtain ⟨_,_,⟨Z⟩⟩ := UniqueCFT.Transfer.exists_realization (ν := ν) hμ
  obtain ⟨w,hw,hb,he⟩ := H Z o hr _ (nearby_coord Z D hT true)
  obtain ⟨v,hv,hc,hf⟩ := H Z o hr _ (nearby_coord Z D hT false)
  refine ⟨_,Submodule.add_mem _ (complexVector_mem hw)
    (Submodule.smul_mem _ Complex.I (complexVector_mem hv)),?_,?_⟩
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Complex.norm_I,one_mul,complex_norm,complex_norm,add_mul]
    have h (i : Bool) : C * (‖(magnetic μ).coord T i‖ + 1) ≤ C * (‖T‖ + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add ((magnetic μ).coord_norm T i) le_rfl)
        (zero_le_one.trans hC)
    exact add_le_add (hb.trans (h true)) (hc.trans (h false))
  · exact complex_of_real hμ (fun F hF _ => he F hF) (fun F hF _ => hf F hF)

end UniqueCFT.StripWindow.Interior
end
