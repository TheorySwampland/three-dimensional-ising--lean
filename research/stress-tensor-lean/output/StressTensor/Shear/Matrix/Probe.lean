module

public import StressTensor.Shear.Matrix.Basic
public import StressTensor.Shear.Fusion.Action
public import StressTensor.Joint.Probe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Passing from magnetic cube predictors to normalized magnetic probes
on an enclosing round sphere. Only the magnetic family enters here. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Element

open MeasureTheory Filter UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation Submodule
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Joint StressTensor.Shear.Fusion
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ μ₀ : FieldLaw} {Δ r τ : ℝ} {z : ℝ → NormalizationFactor} {R : WightmanFamily 2}
    {V : Point 2 → ℝ → Ambient μ} {x : Point 2} {f : ℕ → RealTest}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hm : Lower.Magnetic μ Δ)

include hm in
theorem sample_mem (f : RealTest) : MemLp (fun ω : TemperedField => ω f) 2 μ.toMeasure := by
  apply (memLp_two_iff_integrable_sq (continuous_eval_const f).aestronglyMeasurable).mpr
  simpa only [sq,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    using hm.products 2 ![f,f]

def probe (f : RealTest) : Ambient μ := (sample_mem hm f).toLp _

theorem probe_ae (f : RealTest) : probe hm f =ᵐ[μ.toMeasure] fun ω => ω f :=
  (sample_mem hm f).coeFn_toLp

theorem probe_transport (x : Point 2) (hr : 0 < r) (f : RealTest) :
    place hμ hm.scale x r (probe hm f) = r^Δ • probe hm (transport x hr f) := by
  apply Lp.ext
  have ht := (move_ae hm.scale (-Real.log r) (probe hm f)).trans
    ((sample_preserving hm.scale _).quasiMeasurePreserving.ae_eq_comp (probe_ae hm f))
  refine ((shift_ae hμ x _).trans
    ((shift_preserving hμ x).quasiMeasurePreserving.ae_eq_comp ht)).trans ?_
  filter_upwards [Lp.coeFn_smul (r^Δ) (probe hm (transport x hr f)),
    probe_ae hm (transport x hr f)] with ω hω hω'
  rw [hω,Pi.smul_apply,hω']
  exact sample_transport Δ x hr ω f

theorem probe_reflect (y : Point 2) (f : RealTest) :
    reflectLp hμ y (probe hm f) = probe hm ((mirror y).pull f) := by
  apply Lp.ext
  exact ((reflectLp_ae hμ y _).trans
    (((mirror y).preserving hμ).quasiMeasurePreserving.ae_eq_comp
      (probe_ae hm f))).trans (probe_ae hm _).symm

structure MagneticProbes (V : Point 2 → ℝ → Ambient μ) (τ : ℝ) : Prop where
  law : ∀ x, ShellLaw x (V x)
  limit : ∀ {x : Point 2} {f : ℕ → RealTest}, Pinches x f → ∀ r, 0 < r →
    ∀ G ∈ localSpace μ (outsideAt x r),
      Tendsto (fun n => ⟪probe hm (f n),G⟫) atTop (𝓝 ⟪τ • V x (r/4),G⟫)

theorem magnetic_probes (h : IsMagneticCFTLimit ν z μ₀ R Δ) (hl : IsFullScalingLimit ν p μ)
    (hv : MagneticFamily ν p μ z V) :
    MagneticProbes hm V (probeScale μ₀ p)⁻¹ := by
  refine ⟨hv.law hl hm.scale,?_⟩
  intro x f hf r hr G hG
  have hs : 0 < probeScale μ₀ p := (UniqueCFT.full_weak_limit_scale h.1.1 h.2.1.nonzero p).1
  have he : G ∈ KernelScale.space μ (exterior x (r/4)) := by
    refine localSpace_mono μ ?_ hG
    intro y hy
    change r < radius (y-x) at hy
    change r/4 < dist y x
    rw [dist_eq_norm]
    linarith only [hr,hy,radius_bound (y-x)]
  obtain ⟨U,ht,hU⟩ := hf.forecast h hl hm.scale hv (show 0 < r/4 by positivity)
  refine (((ht.const_smul (probeScale μ₀ p)⁻¹).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := G)))).congr' ?_
  filter_upwards [hU] with n hn
  obtain ⟨_,F,hF,hf⟩ := hn
  have heq : F = probeScale μ₀ p • probe hm (f n) := by
    apply Lp.ext
    filter_upwards [hF,probe_ae hm (f n),Lp.coeFn_smul (probeScale μ₀ p) (probe hm (f n))]
      with ω hω hω' hω''
    rw [hω,hω'',Pi.smul_apply,hω',smul_eq_mul]
  rw [hf,← map_smul,inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr he,heq,inv_smul_smul₀ hs.ne']

end StressTensor.Shear.Element
end
