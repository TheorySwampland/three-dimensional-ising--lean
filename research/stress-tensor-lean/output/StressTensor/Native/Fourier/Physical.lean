module

public import StressTensor.Native.Fourier.Limit
public import StressTensor.Probe.Law
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import NonzeroQFT.Magnetization

/-! Conversion of the physical magnetic unit to the sample unit. The
Fourier test is rescaled by the exact inverse limiting standard deviation.
There is no implicit choice of the microscopic normalization. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Fourier

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open MeasureTheory UniqueCFT.Coupling UniqueCFT.Transfer
open scoped Topology RealInnerProductSpace

variable {μ : FieldLaw} {V : Set (Point 2)}

open StressTensor.Joint (probeScale physical_limit)
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Entropy.Kosaki (inner_of_sample)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (continuous_rawMagnetization)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {u : ℕ → Mirror.Ambient ν} {C : ℝ} {η : FieldLaw} {x : Ambient η}
    {z : ℝ → NormalizationFactor} {R : WightmanFamily 2} {Δ : ℝ}
    {l : Bool → Cylinder.Test V → ℝ}

def scaled (c : ℝ) (f : Cylinder.Test V) : Cylinder.Test V :=
  let h := tsupport_smul_subset_right (fun _ => c) (⇑f.val)
  ⟨c • f.val, f.property.1.of_isClosed_subset (isClosed_tsupport _) h, h.trans f.property.2⟩

theorem wave_dist (b : Bool) (s t : ℝ) : ‖wave b s - wave b t‖ ≤ ‖s - t‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  cases b
  · exact Real.abs_cos_sub_cos_le s t
  · exact Real.abs_sin_sub_sin_le s t

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

theorem wave_mem (b : Bool) (v : Lp ℝ 2 P) :
    MemLp (fun ω => wave b (v ω)) 2 P :=
  MemLp.of_bound ((wave_continuous b).measurable.comp
    (Lp.stronglyMeasurable v).measurable).aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact wave_bound _ _)

def applyWave (b : Bool) (v : Lp ℝ 2 P) : Lp ℝ 2 P := (wave_mem b v).toLp _

theorem applyWave_ae (b : Bool) (v : Lp ℝ 2 P) :
    applyWave b v =ᵐ[P] fun ω => wave b (v ω) := (wave_mem b v).coeFn_toLp

theorem applyWave_continuous (b : Bool) : Continuous (applyWave b (P := P)) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro v w
  rw [NNReal.coe_one, one_mul]
  rw [dist_eq_norm,dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (applyWave b v) (applyWave b w),
    applyWave_ae b v, applyWave_ae b w, Lp.coeFn_sub v w] with ω he hv hw he'
  rw [he, he', Pi.sub_apply, Pi.sub_apply, hv, hw]
  exact wave_dist _ _ _

end

def ZMomentLimit (z : ℝ → NormalizationFactor) (a : ℕ → ℝ) (u : ℕ → Mirror.Ambient ν)
    (l : Bool → Cylinder.Test V → ℝ) : Prop :=
  ∀ b f, Tendsto (fun n => ∫ σ, u n σ *
    wave b ((z (a n) : ℝ) * rawMagnetization (a n) σ f.val) ∂ν.val.toMeasure) atTop (𝓝 (l b f))

theorem ZMomentLimit.comp (h : ZMomentLimit z a u l) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    ZMomentLimit z (a ∘ s) (u ∘ s) l :=
  fun b f => (h b f).comp hs

theorem ZMomentLimit.represents (h : ZMomentLimit z a u l)
    (hlim : IsMagneticCFTLimit ν z μ R Δ) (w : Realization ν p a η)
    (hb : ∀ᶠ n in atTop, ‖u n‖ ≤ C)
    (hw : Kernel.Weak (bulkMap η) (fun n => Kernel.lift w n (u n)) x) :
    Represents (fun b f => l b (scaled (probeScale μ p)⁻¹ f)) x := by
  have hbd : IsBoundedUnder (· ≤ ·) atTop (fun n => ‖u n‖) := ⟨C,hb⟩
  obtain ⟨D,hD⟩ := hbd.bddAbove_range
  have hB (n) : ‖Kernel.lift w n (u n)‖ ≤ D :=
    ((Kernel.lift w n).norm_map _).trans_le (hD (Set.mem_range_self _))
  intro b f
  let g := scaled (probeScale μ p)⁻¹ f
  obtain ⟨U,Y,hU,hY,hT⟩ := physical_limit w hlim.1.1 hlim.2.1.nonzero g.property.1
  have hp := Probe.probeScale_pos hlim p
  have he : applyWave b (bulkMap η Y) = bulkMap η (probe η b f).val := by
    apply Lp.ext
    filter_upwards [applyWave_ae b (bulkMap η Y), Lp.coeFn_compMeasurePreserving Y (limit_law η),
      (limit_law η).quasiMeasurePreserving.ae_eq_comp hY,
      Lp.coeFn_compMeasurePreserving (probe η b f).val (limit_law η),
      (limit_law η).quasiMeasurePreserving.ae_eq_comp (probe_ae η b f)] with ω h1 h2 h3 h4 h5
    change bulkMap η Y ω = _ at h2
    change bulkMap η (probe η b f).val ω = _ at h4
    rw [h1,h2,h3,h4,h5]
    simp only [Function.comp_apply, g, scaled, map_smul, smul_eq_mul, mul_inv_cancel_left₀ hp.ne']
  have ha := (applyWave_continuous b).continuousAt.tendsto.comp hT
  rw [he] at ha
  refine tendsto_nhds_unique ((hw.moving hB ha).congr' ?_) (h b g)
  filter_upwards [hU] with n hn
  rw [real_inner_comm]
  have hh : Measurable (fun σ => wave b ((z (a n) : ℝ) * rawMagnetization (a n) σ g.val)) := by
    exact (wave_continuous b).measurable.comp (measurable_const.mul
      ((continuous_eval_const g.val).measurable.comp
        (continuous_rawMagnetization (w.limit.1.1 n)).measurable))
  refine inner_of_sample (w.measure n) (Lp.stronglyMeasurable (u n)).measurable hh
    (Kernel.lift_ae w n (EventuallyEq.rfl (f := ⇑(u n)))) ?_
  filter_upwards [applyWave_ae b (U n), hn] with ω h1 h2
  exact h1.trans (congrArg (wave b) h2)

theorem ZMomentLimit.change (h : ZMomentLimit z a u l)
    (hlim : IsMagneticCFTLimit ν z μ R Δ) (p : NormalizationTest)
    (ha : IsVanishingMesh a) (hb : ∀ᶠ n in atTop, ‖u n‖ ≤ C) :
    MomentLimit p a u (fun b f => l b (scaled (probeScale μ p)⁻¹ f)) := by
  intro b f
  apply tendsto_of_subseq_tendsto
  intro t ht
  have hm : IsVanishingMesh (a ∘ t) := ⟨fun _ => ha.1 _, ha.2.comp ht⟩
  obtain ⟨s,hs,⟨w⟩⟩ := Probe.realization hlim p hm
  have hu := hs.tendsto_atTop.eventually (ht.eventually hb)
  obtain ⟨k,y,hk,_,hw⟩ := extract w hu
  have hk' := hk.tendsto_atTop
  have he := (((h.comp ht).comp hs.tendsto_atTop).comp hk').represents
    hlim (w.comp hk') (hk'.eventually hu) hw b f
  rw [← he]
  exact ⟨s ∘ k, weak_moment (w.comp hk') (hk'.eventually hu) hw b f⟩

end StressTensor.Native.Fourier
end
