module

public import UniqueCFT.Model.Loop.RollPayment
public import UniqueCFT.Model.Loop.CollarLimit
public import UniqueCFT.Model.Loop.ProbeDisk
public import UniqueCFT.Model.Loop.RollDCT
public import UniqueCFT.Selection.Loop.RollOrder

/-! The one-sided comparison of the two measured cap columns on a
common limiting field. The fixed cutoff is chosen before the mesh
index and can be smaller on the receiving side. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Filter MeasureTheory Set Real Entropy Entropy.Sweep Entropy.Pulse
open Selection Selection.Loop GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology NNReal

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t u : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}

theorem collar (f : FixedArmLimit hμ hR α t)
    (hα : 0 < α) (ht : GuardTransfer hμ hR t)
    (ha : ∀ τ, FixedArmLimit hμ hR α τ → GNS.UnitAcross hμ hR τ)
    (H : LoopData P (planeEntropy ν) (log 2)) (hQ : Q.Centered) :
    Q.CollarBound H t :=
  f.collar_bound hα ht (fun v hv => hv.probe_disk (ha v hv)) H hQ

theorem rolls (f : FixedArmLimit hμ hR α t) (g : FixedArmLimit hμ hR α u)
    (hα : 0 < α) (ht : GuardTransfer hμ hR t)
    (ha : ∀ τ, FixedArmLimit hμ hR α τ → GNS.UnitAcross hμ hR τ)
    (H : LoopData P (planeEntropy ν) (log 2)) (hQ : Q.Centered) :
    Geometry.Collar.Rolls atTop (Q.column H ∘ t) (Q.column H ∘ u) := by
  obtain ⟨L,hL⟩ := hQ.weight_lipschitz
  obtain ⟨C,hC,hB⟩ := hQ.weight_bounded
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with β hβ
  have hs : 0 < sin (β/2) := sin_pos_of_pos_of_lt_pi (half_pos hβ.1)
    (by linarith only [hβ.2,pi_pos])
  refine RollEstimate.remove hs L.coe_nonneg ?_
  intro κ hκ ε hε
  let x := κ/2048
  let k := x/4
  have hx : x ∈ Ioc 0 (κ/2048) := ⟨div_pos hκ.1 (by norm_num),le_rfl⟩
  have hκ' : κ ∈ Ioc (0:ℝ) 1 := ⟨hκ.1,hκ.2.le.trans (sin_le_one _)⟩
  have hx' : x ∈ Ioc 0 (1/32) := ⟨hx.1,by linarith only [hx.2,hκ'.2]⟩
  have hk : k ∈ Ioo (0:ℝ) (x/2) := by unfold k; constructor <;> linarith only [hx.1]
  have hz : k ∈ Ioc (0:ℝ) 1 := ⟨hk.1,by linarith only [hk.2,hx'.2]⟩
  have he : 0 < ε/4 := by positivity
  have hd : 0 < (x/2-k)/2 := half_pos (sub_pos.mpr hk.2)
  filter_upwards [self_mem_nhdsWithin,AngularProbe.small_length hd C,
    f.roll_payment hα ht H hQ hL hβ hκ hx he, hQ.receiving H hL hx' hk]
    with h (hh : 0 < h) hh' hsend hreceive
  have hb : k+2*(h*C) ≤ x/2 := by linarith only [hh']
  have hb' : 2*(h*C) ≤ x/2 := by linarith only [hb,hk.1]
  have hr : 0+2*(h*C) ≤ x/2 := by simpa using hb'
  refine RollEstimate.combine (A := fun j => (Q.column H (t j)).interior β)
    (B := fun j d => (Q.column H (u j)).interior d)
    (Z := fun v j => ∫ a, Q.frontRead (planeEntropy ν) (u j) x k (v*h) a ∂Q.rollLaw)
    hh hε hz hsend (fun v hv d hd j => hreceive v hv d hd d ⟨hd.1,le_rfl⟩ (u j))
    (f.linear_limit hα ha hQ hC hB hκ' hx hh.le hb')
    (g.front_limit hα ha hQ hC hB hx' le_rfl hh.le hr)
    (f.integral_order hα ha hQ hC hB hκ' hx hh.le hb')
    (g.integral_shrink hα ha hQ hC hB hx' hk.1.le hh.le hb hk.2) ?_
  intro v hv
  have hv' := mul_le_of_le_one_left hh.le hv.2
  exact g.front_limit hα ha hQ hC hB hx' hk.1.le (mul_pos hv.1 hh).le
    (by linarith only [hb,mul_le_mul_of_nonneg_right hv' hC.le])

end UniqueCFT.FixedArmLimit
end
