module

public import UniqueCFT.Model.Loop.LinearError
public import UniqueCFT.Selection.Loop.RollEstimate

/-! The short linear sweep and the remote-payment estimate use the
same physical test. At fixed cutoff the error can be prescribed as
an arbitrarily small multiple of the length before taking the mesh
limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Filter MeasureTheory Set Real Entropy Entropy.Sweep Entropy.Pulse
open Selection Selection.Loop GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology NNReal

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}
    {β κ x ε : ℝ} {L : ℝ≥0}

theorem roll_payment (f : FixedArmLimit hμ hR α t) (hα : 0 < α)
    (ht : GuardTransfer hμ hR t) (H : LoopData P (planeEntropy ν) (log 2)) (hQ : Q.Centered)
    (hL : LipschitzWith L Q.weight) (hβ : β ∈ Ioo 0 π) (hκ : κ ∈ Ioo 0 (sin (β/2)))
    (hx : x ∈ Ioc 0 (κ/2048)) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ j in atTop,
      (1-κ/sin (β/2))*(h/(1+h*L)*(Q.column H (t j)).interior β) ≤
        (∫ a, Q.linearRead (planeEntropy ν) (t j) x κ h a ∂Q.rollLaw) + ε*h := by
  let η := (sin (β/2)-κ)/2
  have ha : 0 < η := half_pos (sub_pos.mpr hκ.2)
  have he : κ+η < sin (β/2) := by unfold η; linarith only [hκ.2]
  have hk : κ ∈ Ioo (0:ℝ) 1 := ⟨hκ.1,hκ.2.trans_le (sin_le_one _)⟩
  obtain ⟨C,hC,hB⟩ := hQ.weight_bounded
  obtain ⟨y,hy,hu⟩ := ((show ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z from self_mem_nhdsWithin).and
    (f.roll_error hα ht hQ hC hB ha hε)).exists
  filter_upwards [self_mem_nhdsWithin,hQ.sending H hL hk hβ ha he hx hy,
    AngularProbe.small_length (by norm_num : (0:ℝ)<1/8) C] with h hh hs hl
  filter_upwards [hu] with j hj
  exact (hs (t j)).trans (add_le_add le_rfl
    (hj _ (Ioo_subset_Icc_self hk) h (le_of_lt hh) hl).2)

end UniqueCFT.FixedArmLimit
end
