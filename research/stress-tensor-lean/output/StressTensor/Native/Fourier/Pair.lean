module

public import StressTensor.Native.Fourier.Source
public import StressTensor.Lower.Window.Product
public import StressTensor.Lower.Radial.Separated
import NonzeroQFT.Magnetization

/-! The same limiting exterior form that acts on the bounded Fourier
tests has the prescribed value on a pair of exterior magnetic readings.
Each magnetic factor contributes one standard deviation. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Fourier

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open MeasureTheory UniqueCFT.Coupling UniqueCFT.Transfer
open scoped Topology RealInnerProductSpace

variable {μ : FieldLaw} {V : Set (Point 2)}
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (continuous_rawMagnetization)
open UniqueCFT.Entropy.Kosaki (inner_of_sample)
open Lower (Magnetic Exterior)
open Joint (probeScale)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {η : FieldLaw} {z : ℝ → NormalizationFactor} {R : WightmanFamily 2} {Δ : ℝ}
    {u : ℕ → Mirror.Ambient ν} {C : ℝ} {x : Ambient η} {f g : RealTest}
    {l : Bool → UnitTest → ℝ}

private theorem weak_pair (hlim : IsMagneticCFTLimit ν z μ R Δ)
    (w : Realization ν p a η) (hm : Magnetic η Δ)
    (hb : ∀ᶠ n in atTop, ‖u n‖ ≤ C)
    (hw : Kernel.Weak (bulkMap η) (fun n => Kernel.lift w n (u n)) x)
    (he : Exterior 1 f g) :
    Tendsto (fun n => ∫ σ, u n σ * Lower.Window.probes z (a n) f g σ ∂ν.val.toMeasure)
      atTop (𝓝 ((probeScale μ p)^2 * ⟪x,hm.vector f g⟫)) := by
  have hbd : IsBoundedUnder (· ≤ ·) atTop (fun n => ‖u n‖) := ⟨C,hb⟩
  obtain ⟨D,hD⟩ := hbd.bddAbove_range
  have hB (n) : ‖Kernel.lift w n (u n)‖ ≤ D :=
    ((Kernel.lift w n).norm_map _).trans_le (hD (Set.mem_range_self _))
  obtain ⟨Y,hY,hT⟩ := Lower.Window.physical_pair w hm hlim.1.1 hlim.2.1.nonzero
    he.compact_f he.compact_g
  have ht := hw.moving hB hT
  rw [real_inner_smul_left, real_inner_comm x (hm.vector _ _)] at ht
  refine ht.congr' ?_
  filter_upwards [hY] with n hn
  have hp (F : RealTest) : Measurable (fun σ => (z (a n) : ℝ) * rawMagnetization (a n) σ F) :=
    measurable_const.mul ((continuous_eval_const F).measurable.comp
      (continuous_rawMagnetization (w.limit.1.1 n)).measurable)
  rw [real_inner_comm]
  exact inner_of_sample (w.measure n) (Lp.stronglyMeasurable (u n)).measurable
    ((hp f).mul (hp g)) (Kernel.lift_ae w n (EventuallyEq.rfl (f := ⇑(u n)))) hn

theorem ZMomentLimit.pair (h : ZMomentLimit z a u l) (hlim : IsMagneticCFTLimit ν z μ R Δ)
    (hl : IsFullScalingLimit ν p η) (hm : Magnetic η Δ) (ha : IsVanishingMesh a)
    (hb : ∀ᶠ n in atTop, ‖u n‖ ≤ C)
    (hx : Represents (fun b q => l b (scaled (probeScale μ p)⁻¹ q)) x)
    (he : Exterior 1 f g) :
    Tendsto (fun n => ∫ σ, u n σ * Lower.Window.probes z (a n) f g σ ∂ν.val.toMeasure)
      atTop (𝓝 ((probeScale μ p)^2 * ⟪x,hm.vector f g⟫)) := by
  apply tendsto_of_subseq_tendsto
  intro t ht
  have ha' : IsVanishingMesh (a ∘ t) := ⟨fun _ => ha.1 _,ha.2.comp ht⟩
  obtain ⟨s,hs,⟨w⟩⟩ := exists_realization (ν := ν) (hl.isSubsequentialScalingLimit ha')
  have hu := hs.tendsto_atTop.eventually (ht.eventually hb)
  obtain ⟨k,y,hk,_,hw⟩ := extract w hu
  have hK := hk.tendsto_atTop
  have hy := (((h.comp ht).comp hs.tendsto_atTop).comp hK).represents
    hlim (w.comp hK) (hK.eventually hu) hw
  rw [real_inner_comm _ x, hx.agree hy (he.local hm), real_inner_comm y _]
  exact ⟨s ∘ k,weak_pair hlim (w.comp hK) hm (hK.eventually hu) hw he⟩

theorem Matches.pair {E : ExteriorForm η} {L : Values} {A : Tensor}
    (h : Matches E (rescale (probeScale μ p)⁻¹ L))
    (hlim : IsMagneticCFTLimit ν z μ R Δ) (hl : IsFullScalingLimit ν p η)
    (hm : Magnetic η Δ) (ha : IsVanishingMesh a)
    (hz : ZMomentLimit z a u (L A)) (hb : ∀ᶠ n in atTop, ‖u n‖ ≤ C)
    (he : Exterior 1 f g) :
    Tendsto (fun n => ∫ σ, u n σ * Lower.Window.probes z (a n) f g σ ∂ν.val.toMeasure)
      atTop (𝓝 ((probeScale μ p)^2 * E.eval A ⟨hm.vector f g, he.local hm⟩)) := by
  obtain ⟨s,hs,⟨w⟩⟩ := exists_realization (ν := ν) (hl.isSubsequentialScalingLimit ha)
  have hu := hs.tendsto_atTop.eventually hb
  obtain ⟨k,x,hk,_,hw⟩ := extract w hu
  have hK := hk.tendsto_atTop
  have hx := ((hz.comp hs.tendsto_atTop).comp hK).represents
    hlim (w.comp hK) (hK.eventually hu) hw
  rw [h.eval_eq (A := A) hx]
  exact hz.pair hlim hl hm ha hb hx he

end StressTensor.Native.Fourier
end
