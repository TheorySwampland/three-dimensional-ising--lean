module

public import StressTensor.Affine.Rotated.Crop
public import StressTensor.Affine.Rotated.Window

/-! An arbitrary commensurate orientation and the axial orientation
have the same separated readout up to the explicit three losses. The
constants are independent of the selected orientation and denominator. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Response (size size_nonneg)

theorem cut_comparison (ν : CriticalState) (A : Tensor) (ρ : RealTest)
    (hi : ∀ z ∈ tsupport (ρ : Point 2 → ℝ), ‖z‖ < 1/8) :
    ∃ ε η κ : ℝ, 0 < ε ∧ 0 < η ∧ 0 < κ ∧ CutComparison ν ρ A ε η κ := by
  obtain ⟨ε,η,κ,hε,hη,hκ,K,c,hK,hc,hfull⟩ := full_comparison ν A ρ hi
  refine ⟨ε,η,κ,hε,hη,hκ,fun N => ?_⟩
  obtain ⟨B,hB,hcrop⟩ := Frame.crop_moment ν A N
  obtain ⟨C,hC,hcut⟩ :=
    ((Locality.raw_estimate ν A one_pos one_pos).cropMoment le_rfl le_rfl).crop N
  obtain ⟨E,hE,he⟩ := exists_exterior ν
  obtain ⟨r,hr⟩ := eventually_atTop.mp he
  have hp := cost_nonneg ρ hE.le
  refine ⟨K + cost ρ E * (B+C), c, by positivity,hc,?_⟩
  filter_upwards [hfull,hcrop,hcut,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)]
    with s hf hb hd hs R ho hR hu ht M hM hm f T hT G hg
  have hs₁ : (1:ℝ) ≤ s := by exact_mod_cast ho.pos
  have hR₁ : 1 ≤ R := by linarith
  have ha := hr R (by linarith)
  have hM' : (4:ℝ) ≤ M := by exact_mod_cast hM
  have hw := hf R ho hR hu ht f T hT G hg
  have h₁ := f.crop_le ρ ho.pos hR₁ hE.le ha hT hg hm
    (by positivity) (hb R M hM hm f)
  have h₂ := Affine.crop_le (A := A) ρ hR₁ hE.le ha hT hg (by positivity) hm
    (by positivity) (hd ho R M hM' hm)
  have hG := size_nonneg ν G
  have h₃ : 0 ≤ cost ρ E * (B+C) * Exchange.transient R s s η κ := by
    unfold Exchange.transient
    positivity
  have h₄ : 0 ≤ K * (R/s)^3 * (M:ℝ)^(-(N:ℝ)) := by positivity
  rw [abs_sub_comm] at h₁
  unfold Affine.cut
  refine (abs_sub_le _ (f.full ν A ρ R G) _).trans ((add_le_add h₁
    ((abs_sub_le _ (Affine.full ν ρ A R s G) _).trans (add_le_add hw h₂))).trans ?_)
  rw [← add_mul, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ hG
  unfold Exchange.transient at h₃ ⊢
  linarith only [h₃,h₄]

end StressTensor.Affine.Rotated
end
