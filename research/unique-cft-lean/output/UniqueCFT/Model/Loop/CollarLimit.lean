module

public import UniqueCFT.Model.Loop.CollarUniform
public import UniqueCFT.Model.Loop.LinearError
public import UniqueCFT.Selection.Loop.CollarIntegral
public import UniqueCFT.Selection.Loop.CollarModulus

/-! Polar collar control on one fixed endpoint. There is one common
short probe for the two reflected bands and every sample point. Its
duration is chosen after fixing the lower cutoff, and cancels out of
the final estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Filter MeasureTheory Set Real Entropy Entropy.Sweep Entropy.Pulse
open Selection Selection.Loop GNS.Spectrum Geometry.Collar
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology NNReal

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}

private theorem small_duration {C : ℝ} (hC : 0 < C) :
    Tendsto (fun h : ℝ => 2*(h*C)) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hi : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [id_eq,zero_mul,mul_zero] using (hi.mul_const C).const_mul 2
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  exact mul_pos two_pos (mul_pos hh hC)

private theorem cancel_collar {b ℓ C M e A F : ℝ} (hb : 0 < b) (hl : 0 < ℓ)
    (hA : b/16*(ℓ/2*A) ≤ 2*(M*(e*(2*(ℓ*C))*b)+F)) (hF : F ≤ e*b*ℓ) :
    A ≤ 64*(M*(2*C)+1)*e := by
  apply le_of_mul_le_mul_left _ (mul_pos hb hl)
  linarith only [hA,hF]

theorem collar_bound (f : FixedArmLimit hμ hR α t) (hα : 0 < α)
    (ht : GuardTransfer hμ hR t) (hp : ∀ v, FixedArmLimit hμ hR α v → ProbeContact hμ hR v)
    (H : LoopData P (planeEntropy ν) (log 2)) (hQ : Q.Centered) :
    Q.CollarBound H t := by
  obtain ⟨C,hC,hB⟩ := hQ.weight_bounded
  obtain ⟨L,hL⟩ := hQ.weight_lipschitz
  let K := 64*(Q.rollLaw.real univ*(2*C)+1)
  have hK : 0 < K := by
    have hn : 0 ≤ Q.rollLaw.real univ := measureReal_nonneg
    unfold K
    positivity
  apply AngularProbe.collar_modulus
  intro ε hε
  have he := div_pos hε hK
  filter_upwards [f.collar_uniform hα hp he,
    Ioc_mem_nhdsGT (show (0:ℝ) < 1/1024 by norm_num)] with b hb hb' δ hδ
  have g : Probe.Valid b δ := ⟨hb',hδ⟩
  obtain ⟨y,hy,hu⟩ := ((show ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y from self_mem_nhdsWithin).and
    (f.roll_error hα ht hQ hC hB g.margin_pos (mul_pos he hb'.1))).exists
  obtain ⟨h,hh,hs,hl,hw,hv⟩ := ((show ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z from self_mem_nhdsWithin).and
    (((small_duration hC).eventually (g.shortly one_pos)).and
      ((AngularProbe.small_length (show (0:ℝ) < 1/2 by norm_num) L).and
        ((AngularProbe.small_length (show (0:ℝ)<1/8 by norm_num) C).and
          (AngularProbe.small_length (show 0 < y/8 by positivity) C))))).exists
  have hstay (z) := mul_le_mul_of_nonneg_left (hB z) hh.le
  have hbox (z) : h*Q.weight z ≤ 1/8 := (hstay z).trans hw
  have hrun (z) (hz : z ∈ contacts) : h*Q.weight z ≤ (z.1-z.2)/2*(2*(h*C)) := by
    have hr := mul_le_mul_of_nonneg_right (contacts_radii hz).2.1 (mul_pos hh hC).le
    linarith only [hr,hstay z,mul_pos hh hC]
  have hfar (z) (hz : z ∈ contacts) : 4*(h*Q.weight z) ≤ y*((z.1-z.2)/2) := by
    have hr := mul_le_mul_of_nonneg_left (contacts_radii hz).2.1 hy.le
    linarith only [hr,hstay z,hv,hy]
  filter_upwards [hu,hb hs (mul_pos two_pos (mul_pos hh hC))] with j hj hprobe
  have hcost := hj _ (Ioo_subset_Icc_self g.slope_mem) h hh.le hw
  have hmain := hQ.collar_integral H (t j) hs hL hh.le hbox hrun hl hfar hprobe hcost.1
  have hh' := cancel_collar hb'.1 hh hmain hcost.2
  exact hh'.trans_eq (mul_div_cancel₀ ε hK.ne')

end UniqueCFT.FixedArmLimit
end
