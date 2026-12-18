module

public import StressTensor.Joint.Spin.Pinch
public import StressTensor.Joint.Fusion.Local
import UniqueCFT.Conformal.Radial.Event

/-! A smaller-radius prediction costs a bounded L² norm. Projecting it
across one positive gap gives a bound uniform in the shrinking test.
This allows completely arbitrary L² exterior tests on a magnetic pair. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Submodule
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Coupling
open UniqueCFT.Radial (Ambient localSpace localSpace_mono event_estimate)
open KernelScale (space)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {p : NormalizationTest}
    {μ₀ μ : FieldLaw} {R : WightmanFamily 2} {Δ ρ C : ℝ} {x : Point 2}
    {V : Point 2 → ℝ → Ambient μ} {U W : Set (Point 2)}

private theorem projected_upper (hC : 0 < C)
    (h : ∀ A B : Set TemperedField, MeasurableSet[localField U] A →
      MeasurableSet[localField W] B →
      μ.toMeasure.real (A ∩ B) ≤ C * μ.toMeasure.real A * μ.toMeasure.real B)
    {F : Ambient μ} (hf : F ∈ localSpace μ U) :
    ∀ᵐ ω ∂μ.toMeasure, ((space μ W).starProjection F) ω ≤ C * ‖F‖ := by
  let M := μ.toMeasure
  let y := (space μ W).starProjection F
  have hy : y ∈ space μ W := (space μ W).starProjection_apply_mem F
  have ho : AEStronglyMeasurable[localField W] y M :=
    mem_lpMeas_iff_aestronglyMeasurable.mp hy
  let g := ho.mk y
  let B := {ω | C * ‖F‖ < g ω}
  have hb : MeasurableSet[localField W] B :=
    measurableSet_lt measurable_const ho.stronglyMeasurable_mk.measurable
  have hb' := localField_le W B hb
  let w := indicatorConstLp 2 hb' (measure_ne_top M B) (1 : ℝ)
  have hw : w ∈ space μ W := mem_lpMeas_indicatorConstLp (localField_le _) hb _
  have hp : (∫ ω in B, g ω ∂M) = ∫ ω in B, F ω ∂M := by
    rw [integral_congr_ae (ae_restrict_of_ae ho.ae_eq_mk.symm),
      ← L2.inner_indicatorConstLp_one hb' (measure_ne_top M B),
      ← L2.inner_indicatorConstLp_one hb' (measure_ne_top M B)]
    change ⟪w,(space μ W).starProjection F⟫ = ⟪w,F⟫
    rw [← inner_starProjection_left_eq_right,starProjection_eq_self_iff.mpr hw]
  have hz : M B = 0 := by
    by_contra hn
    have hi : Integrable g M := ((Lp.memLp y).integrable (by norm_num)).congr ho.ae_eq_mk
    have ht := setIntegral_gt_gt (mul_nonneg hC.le (norm_nonneg F))
      (f := g) hi.integrableOn hn
    exact (ht.trans_eq hp).not_ge ((le_abs_self _).trans (event_estimate hC h hb hf))
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz,ho.ae_eq_mk] with ω hω he
  exact he.trans_le (not_lt.mp hω)

theorem separated_projection (hl : IsFullScalingLimit ν p μ) (x : Point 2) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ F ∈ space μ (Metric.ball x (2 * (ρ / 4))),
      ∀ᵐ ω ∂μ.toMeasure, |((space μ (exterior x ρ)).starProjection F) ω| ≤ C * ‖F‖ := by
  obtain ⟨_,⟨w⟩⟩ := exists_sample (ν := ν) hl
  have hsep : ∀ u ∈ Metric.ball x (2 * (ρ / 4)), ∀ v ∈ exterior x ρ, ρ / 2 ≤ dist u v := by
    intro u hu v hv
    have hd := dist_triangle v u x
    rw [dist_comm v u] at hd
    linarith only [hd,Metric.mem_ball.mp hu, show ρ < dist v x from hv]
  obtain ⟨C,hC,h⟩ := exists_separated_events w.limit Metric.isBounded_ball ⟨_,half_pos hρ,hsep⟩
  have hc := zero_lt_one.trans_le hC
  have hh := fun A B hA hB => (h A B hA hB).2.trans_eq (mul_assoc _ _ _).symm
  refine ⟨C,hc,fun F hf => ?_⟩
  have hn := projected_upper hc hh ((space μ (Metric.ball x (2 * (ρ / 4)))).neg_mem hf)
  rw [map_neg,norm_neg] at hn
  filter_upwards [projected_upper hc hh hf,hn,Lp.coeFn_neg
    ((space μ (exterior x ρ)).starProjection F)] with ω hp hm he
  rw [he] at hm
  exact abs_le.mpr ⟨neg_le.mp hm,hp⟩

theorem Pinches.capped (h : IsMagneticCFTLimit ν z μ₀ R Δ)
    (hl : IsFullScalingLimit ν p μ) (hs : IsScaleCovariant μ Δ)
    (hv : MagneticFamily ν p μ z V) {f : ℕ → RealTest} (hf : Pinches x f) (hρ : 0 < ρ) :
    ∃ (Y : ℕ → Ambient μ) (B : ℝ), Tendsto Y atTop (𝓝 (V x ρ)) ∧
      ∀ᶠ n in atTop, (∀ᵐ ω ∂μ.toMeasure, |Y n ω| ≤ B) ∧
        Y n ∈ space μ (Metric.ball x (2 * ρ)) ∧
        ∃ F : Ambient μ, (F =ᵐ[μ.toMeasure] fun ω => probeScale μ₀ p * ω (f n)) ∧
          Y n = (space μ (exterior x ρ)).starProjection F := by
  obtain ⟨Y,hy,hY⟩ := hf.forecast h hl hs hv hρ
  obtain ⟨X,hx,hX⟩ := hf.forecast h hl hs hv (show 0 < ρ / 4 by positivity)
  obtain ⟨C,hC,hcap⟩ := separated_projection hl x hρ
  have hle : space μ (exterior x ρ) ≤ space μ (exterior x (ρ / 4)) :=
    localSpace_mono μ fun _ hy => lt_trans (show ρ / 4 < ρ by linarith) hy
  refine ⟨Y,C * (‖V x (ρ / 4)‖ + 1),hy,?_⟩
  filter_upwards [hY,hX,hx.norm.eventually_le_const (lt_add_one _)] with n hn hq hb
  refine ⟨?_,hn⟩
  obtain ⟨_,F,hF,hf⟩ := hn
  obtain ⟨hX',G,hG,hg⟩ := hq
  have he : F = G := Lp.ext (hF.trans hG.symm)
  have hproj : Y n = (space μ (exterior x ρ)).starProjection (X n) := by
    rw [hf,hg,he]
    exact (DFunLike.congr_fun (starProjection_comp_starProjection_of_le hle) G).symm
  rw [hproj]
  exact (hcap _ hX').mono fun _ hω => hω.trans (mul_le_mul_of_nonneg_left hb hC.le)

end StressTensor.Joint
end
