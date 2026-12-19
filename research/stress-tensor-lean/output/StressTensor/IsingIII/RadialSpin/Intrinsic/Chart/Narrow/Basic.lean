module

public import StressTensor.IsingIII.DoubleCone.Euclidean.Identity
public import StressTensor.Shear.Fusion.Probe
public import UniqueCFT.Conformal.Radial.Chart
import Mathlib.Tactic.FinCases

/-! A nonnegative packet carried by the ball chart and reflected in
time pinches at the reflected image after normalizing its mass. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open MeasureTheory Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Coupling UniqueCFT.GNS.Spectrum.Wick
open StressTensor.IsingIII.DoubleCone
open scoped Topology

variable {x : Point 2} {f g : ℕ → RealTest}

theorem narrow_tsupport (hf : Joint.Pinches x f) {s : Set (Point 2)} (hs : s ∈ 𝓝 x) :
    ∀ᶠ n in atTop, tsupport ⇑(f n) ⊆ s := by
  obtain ⟨δ, hδ, hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hs
  exact (hf δ hδ).mono fun _ hn =>
    (closure_minimal hn.support Metric.isClosed_closedBall).trans hd

theorem narrow_away (hx : x ≠ ex) (hf : Joint.Pinches x f) :
    ∀ᶠ n in atTop, ex ∉ tsupport ⇑(f n) := by
  have hp : {ex}ᶜ ∈ 𝓝 x := isOpen_compl_singleton.mem_nhds hx
  exact (narrow_tsupport hf hp).mono fun _ hn h => hn h rfl

theorem continuousAt_k (hx : x ≠ ex) : ContinuousAt k x := by
  have hr : Continuous (fun y : Point 2 => radius y ^ 2) := by
    simp only [euclidean_square]
    fun_prop
  have hd : Continuous euclideanDenom := by unfold euclideanDenom; fun_prop
  have hp := (euclideanDenom_pos hx).ne'
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · change ContinuousAt (fun y => (1 - radius y ^ 2) / euclideanDenom y) x
    fun_prop (disch := exact hp)
  · change ContinuousAt (fun y => -(2 * y 0 / euclideanDenom y)) x
    fun_prop (disch := exact hp)
  · change ContinuousAt (fun y => 2 * y 2 / euclideanDenom y) x
    fun_prop (disch := exact hp)

theorem narrow_nonnegative (Δ : ℝ) (hx : x ≠ ex) (hf : Joint.Pinches x f)
    (hg : ∀ᶠ n in atTop, tsupport ⇑(g n) ⊆ k '' tsupport ⇑(f n))
    (he : ∀ᶠ n in atTop, ∀ y, y ≠ ex → g n (k y) = euclideanScale y ^ (Δ - 3) * f n y) :
    ∀ᶠ n in atTop, ∀ z, 0 ≤ g n z := by
  filter_upwards [hf 1 one_pos, narrow_away hx hf, hg, he] with n hn hp hs hw z
  by_cases hz : g n z = 0
  · exact hz.ge
  obtain ⟨y, hy, rfl⟩ := hs (subset_tsupport _ hz)
  have hne : y ≠ ex := fun h => hp (h ▸ hy)
  rw [hw y hne]
  exact mul_nonneg (Real.rpow_nonneg (euclideanScale_pos hne).le _) (hn.nonneg _)

private theorem timeMirror_twice (y : Point 2) :
    timeMirror.motion (timeMirror.motion y) = y := by
  rw [UniqueCFT.Radial.Chart.mirror_apply, UniqueCFT.Radial.Chart.mirror_apply]
  funext i
  fin_cases i <;> simp

theorem k_narrow_of_positive (Δ : ℝ) (hx : x ≠ ex) (hf : Joint.Pinches x f)
    (hg : ∀ᶠ n in atTop, tsupport ⇑(g n) ⊆ k '' tsupport ⇑(f n))
    (he : ∀ᶠ n in atTop, ∀ y, y ≠ ex → g n (k y) = euclideanScale y ^ (Δ - 3) * f n y)
    (hm : ∀ᶠ n in atTop, 0 < ∫ z, g n z) :
    Joint.Pinches (theta (k x)) (fun n => timeMirror.pull ((∫ z, g n z)⁻¹ • g n)) := by
  intro δ hδ
  have hc : ContinuousAt (timeMirror.motion ∘ k) x :=
    timeMirror.motion.continuous.continuousAt.comp (continuousAt_k hx)
  have ht := narrow_tsupport hf (hc.preimage_mem_nhds (Metric.closedBall_mem_nhds _ hδ))
  filter_upwards [hg, narrow_nonnegative Δ hx hf hg he, hm, ht] with n hs hn hp hd
  refine ⟨fun z => ?_, ?_, ?_⟩
  · rw [Rigid.pull_apply, smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_pos.mpr hp).le (hn _)
  · have hi : (∫ z, g n (timeMirror.motion z)) = ∫ z, g n z :=
      (Shear.Fusion.rigid_volume timeMirror).integral_comp
        timeMirror.motion.toMeasurableEquiv.measurableEmbedding (g n)
    simp only [Rigid.pull_apply, smul_apply, smul_eq_mul]
    rw [integral_const_mul, hi, inv_mul_cancel₀ hp.ne']
  intro z hz
  rw [Function.mem_support, Rigid.pull_apply, smul_apply, smul_eq_mul] at hz
  obtain ⟨y, hy, hzy⟩ := hs (subset_tsupport _ (right_ne_zero_of_mul hz))
  have hdist : timeMirror.motion (k y) ∈ Metric.closedBall (timeMirror.motion (k x)) δ := hd hy
  rw [hzy, timeMirror_twice, UniqueCFT.Radial.Chart.mirror_apply] at hdist
  exact hdist

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
