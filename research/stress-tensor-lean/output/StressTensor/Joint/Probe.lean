module

public import StressTensor.Joint.Probe.Exchange
public import StressTensor.Joint.Fusion.Pair

/-! Pinching arbitrary positive unit windows recovers the same
magnetic-pair vector on every exterior record, in the exact variance
unit. Neither stress convergence nor a choice of stress units enters. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Submodule
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Radial (Ambient localSpace outsideAt radius_sub)
open KernelScale (space)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {p : NormalizationTest}
    {μ₀ μ : FieldLaw} {R : WightmanFamily 2} {Δ r : ℝ} {x e : Point 2}
    {V : Point 2 → ℝ → Ambient μ} {D : ShellData μ}
    {f g : ℕ → RealTest}

theorem MagneticFamily.law (hv : MagneticFamily ν p μ z V) (hl : IsFullScalingLimit ν p μ)
    (hs : IsScaleCovariant μ Δ) (x : Point 2) : ShellLaw x (V x) := by
  obtain ⟨a,w,o,ho⟩ := reference (ν := ν) hl x
  exact shell_law w (Kernel.cubic w hs) ho (fun j => magnetic_local z (a j) (o j))
    (fun s hr => (hv x s hr).2 w o ho)

theorem MagneticFamily.pinched (hv : MagneticFamily ν p μ z D.magnetic)
    (h : IsMagneticCFTLimit ν z μ₀ R Δ) (hl : IsFullScalingLimit ν p μ)
    (hs : IsScaleCovariant μ Δ) (hm : Lower.Magnetic μ Δ)
    (hr : 0 < r) (he : radius e = 1) (hf : Pinches (x + r • e) f)
    (hg : Pinches (x - r • e) g) :
    Tendsto (fun n => (space μ (outsideAt x (2 * r))).starProjection
      (hm.vector (f n) (g n))) atTop
      (𝓝 ((probeScale μ₀ p)⁻¹ ^ 2 •
        (space μ (outsideAt x (2 * r))).starProjection (D.pairVector x e r))) := by
  have hρ : 0 < r / 16 := by positivity
  obtain ⟨X,B,hX,hx⟩ := hf.capped h hl hs hv hρ
  obtain ⟨Y,hY,hy⟩ := hg.forecast h hl hs hv hρ
  have hb (q : Point 2) := (hv.law hl hs q).bound _ hρ
  have ht := Probe.packet_tendsto hX hY (B := B) (hx.mono fun _ hn => hn.1) (hb _) (hb _)
  have heq : Probe.packet (μ := μ) (D.magnetic (x + r • e) (r / 16))
      (D.magnetic (x - r • e) (r / 16)) = D.pairVector x e r :=
    Lp.ext ((Probe.packet_ae (hb _) _).trans (D.pair_identify x e hb).symm)
  rw [heq] at ht
  let W := outsideAt x (2 * r)
  let P := (space μ W).starProjection
  have hu : W ⊆ exterior (x + r • e) (r / 16) :=
    Probe.sphere_subset hr (by rw [add_sub_cancel_left,Probe.unit_length hr he])
  have hv' : W ⊆ exterior (x - r • e) (r / 16) :=
    Probe.sphere_subset hr (by rw [radius_sub,sub_sub_cancel,Probe.unit_length hr he])
  have hd := pair_distance x he hr
  have hs' : 0 < probeScale μ₀ p := (UniqueCFT.full_weak_limit_scale h.1.1 h.2.1.nonzero p).1
  refine (((P.continuous.tendsto _).comp ht).const_smul ((probeScale μ₀ p)⁻¹ ^ 2)).congr' ?_
  filter_upwards [hx,hy,hg _ hρ] with n hn hn' hgn
  obtain ⟨hc,hX',F,hF,hfx⟩ := hn
  obtain ⟨_,H,hH,hgy⟩ := hn'
  have hlx := UniqueCFT.Radial.localSpace_mono μ (Probe.ball_subset hr hd) hX'
  have hsupport : tsupport (g n : Point 2 → ℝ) ⊆ exterior (x + r • e) (r / 16) :=
    (closure_minimal hgn.support Metric.isClosed_closedBall).trans
      ((Metric.closedBall_subset_ball (by linarith only [hρ] :
        r / 16 < 2 * (r / 16))).trans (Probe.ball_subset hr (hd.trans_eq (dist_comm _ _))))
  have hlh := Probe.local_evaluation hgn.hasCompactSupport hsupport hH
  have hp : P ((probeScale μ₀ p) ^ 2 • hm.vector (f n) (g n)) =
      P (Probe.packet (μ := μ) (X n) (Y n)) := by
    apply ext_inner_left ℝ
    intro Z
    rw [← inner_starProjection_left_eq_right, ← inner_starProjection_left_eq_right]
    exact Probe.exchange hu hv' hfx hgy hlh hlx ⟨B,hc⟩ (Probe.product_ae hm hF hH)
      ((space μ W).starProjection_apply_mem Z)
  change (probeScale μ₀ p)⁻¹ ^ 2 • P (Probe.packet (μ := μ) (X n) (Y n)) =
    P (hm.vector (f n) (g n))
  rw [← hp,map_smul,inv_pow,inv_smul_smul₀ (pow_ne_zero _ hs'.ne')]

theorem MagneticFamily.pair_test (hv : MagneticFamily ν p μ z D.magnetic)
    (h : IsMagneticCFTLimit ν z μ₀ R Δ) (hl : IsFullScalingLimit ν p μ)
    (hs : IsScaleCovariant μ Δ) (hm : Lower.Magnetic μ Δ) :
    PairTest hm D (probeScale μ₀ p)⁻¹ := by
  intro x e r hr he G hG f g hf hg
  have hfix := starProjection_eq_self_iff.mpr
    (show G ∈ space μ (outsideAt x (2 * r)) from hG)
  have ht := (tendsto_const_nhds (x := G)).inner (𝕜 := ℝ)
    (hv.pinched h hl hs hm hr he hf hg)
  rw [real_inner_smul_right,← inner_starProjection_left_eq_right,hfix] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  rw [← inner_starProjection_left_eq_right,hfix]

end StressTensor.Joint
end
