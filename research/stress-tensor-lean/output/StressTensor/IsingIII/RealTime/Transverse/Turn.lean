module

public import StressTensor.IsingIII.RealTime.Transverse.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rotate a stress shell and a bounded plane reading through the same
angle. The shell is bounded at fixed positive radius, so both exterior
vectors can be arbitrary L² germs of the specified half-planes. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Transverse

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Coupling
open UniqueCFT.Entropy.Kosaki UniqueCFT.Entropy.Planar Wick.Locality
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join planar lift_planar)
open scoped InnerProductSpace ComplexConjugate Topology

attribute [local instance] Wick.plane_le

section Pullback

variable {Ω : Type*} {U V W : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → Ω}

private theorem pull {Y : Type*} [NormedAddCommGroup Y] {g : Ω → Y}
    (hu : MeasurePreserving u μ μ)
    (hl : Measurable[W,U] u)
    (hg : AEStronglyMeasurable[U] g μ) :
    AEStronglyMeasurable[W] (g ∘ u) μ :=
  ⟨hg.mk g ∘ u, hg.stronglyMeasurable_mk.comp_measurable hl,
    hu.quasiMeasurePreserving.ae_eq_comp hg.ae_eq_mk⟩

private theorem turned_product {f : Ω → ℝ} {X : Lp ℂ 2 μ} (hW : W ≤ m₀)
    (hu : MeasurePreserving u μ μ)
    (hv : MeasurePreserving v μ μ)
    (h₁ : Measurable[W,U] u)
    (h₂ : Measurable[W,V] v)
    (hf : AEStronglyMeasurable[U] f μ)
    (hb : ∃ C : ℝ, ∀ᵐ ω ∂μ, |f ω| ≤ C)
    (hx : X ∈ lpMeas ℂ ℂ V 2 μ) :
    ∃ x ∈ lpMeas ℂ ℂ W 2 μ, x =ᵐ[μ] fun ω => (f (u ω) : ℂ) * X (v ω) := by
  have hm := (Complex.continuous_ofReal.comp_aestronglyMeasurable (pull hu h₁ hf)).mul
    (pull hv h₂ (mem_lpMeas_iff_aestronglyMeasurable.mp hx))
  obtain ⟨C,hC⟩ := hb
  have hi : MemLp (fun ω => (f (u ω) : ℂ) * X (v ω)) 2 μ := by
    refine ((Lp.memLp X).comp_measurePreserving hv).of_le_mul (c := C)
      (hm.mono hW) ?_
    filter_upwards [hu.quasiMeasurePreserving.ae hC] with ω hω
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)
  exact ⟨_,mem_lpMeas_iff_aestronglyMeasurable.mpr (hm.congr hi.coeFn_toLp.symm),hi.coeFn_toLp⟩

end Pullback

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : Source h p ha) (M : Unit.Model μ R p) (e : Circle) (y : Place)
    {ξ η : GNS.space R} {m : TemperedField → ℝ} {α β r ρ H K : ℝ}

theorem shell_left (A : Tensor) (hρ : 0 < ρ) (hy : height e (planar y) + 2*ρ ≤ α) :
    D.data.stress (join 0 y) ρ A ∈
      Radial.localSpace (Probe.law μ p) {x | heightAt e x < α} := by
  refine Radial.localSpace_mono _ ?_ (D.localized _ _ hρ)
  intro q hq
  have hh := (abs_le.mp (heightAt_dist e q (planar y))).2
  rw [lift_planar] at hh
  change heightAt e q < α
  linarith only [hh, hy, Metric.mem_ball.mp hq]

theorem turn_stress (A : Tensor) (H : ℝ) (hr : 0 < r) (hρ : 0 < ρ)
    (hy : height e (planar y) + 2*ρ ≤ α)
    (hξ : (M.identification (tangent h p ha) ξ).val ∈ lpMeas ℂ ℂ
      (localGerm {z | -(α-r) < height (-e) z}) 2 (Probe.law μ p).toMeasure) :
    ∃ x ∈ Wick.future (Probe.law μ p), x =ᵐ[(Probe.law μ p).toMeasure]
      leftWord e α H (M.identification (tangent h p ha) ξ).val
        (complexVector (D.data.stress (join 0 y) ρ A)) := by
  have ht := leftTurn_preserving (tangent h p ha) e α
  have hp := (tick_preserving (tangent h p ha) H).comp ht
  have hf := mem_lpMeas_iff_aestronglyMeasurable.mp (shell_left D e y A hρ hy)
  obtain ⟨x,hx,he⟩ := turned_product (localField_le positiveTime) ht hp (leftTurn_local e α) (leftTurn_germ e α hr H)
    hf (D.capped _ _ hρ) hξ
  refine ⟨x,hx,he.trans ?_⟩
  filter_upwards [ht.quasiMeasurePreserving.ae
    (Complex.ofRealCLM.coeFn_compLp (D.data.stress (join 0 y) ρ A))] with ω hw
  simp only [leftWord, Function.comp_apply, complexVector, hw, Complex.ofRealCLM_apply,
    Complex.conj_ofReal, mul_comm]

theorem turn_reading (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    (K : ℝ) (hr : 0 < r)
    (hη : (M.identification hμ η).val ∈ lpMeas ℂ ℂ
      (localGerm {z | β+r < height e z}) 2 (Probe.law μ p).toMeasure)
    (hm : RecordBound (Probe.law μ p).toMeasure globalGerm m)
    (hl : AEStronglyMeasurable[localGerm {z | β+r < height e z}] m (Probe.law μ p).toMeasure) :
    ∃ x ∈ Wick.future (Probe.law μ p), x =ᵐ[(Probe.law μ p).toMeasure]
      rightWord e β K (M.identification hμ η).val m := by
  have ht := rightTurn_preserving hμ e β
  exact turned_product (localField_le positiveTime) ht ((tick_preserving hμ (-K)).comp ht)
    (rightTurn_local e β) (rightTurn_germ e β hr (-K)) (hl.mono (height_germ e β hr)) hm.bound hη

end StressTensor.IsingIII.RealTime.Transverse
end
