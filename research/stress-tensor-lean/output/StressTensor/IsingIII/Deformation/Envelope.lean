module

public import StressTensor.IsingIII.Deformation.Support
public import StressTensor.IsingIII.Score.Gram
import StressTensor.IsingIII.Deformation.Pull
import StressTensor.IsingIII.Strain.Window
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A fixed enlarged test bounds both the original and the transported
profiles. Its value on the relevant ball is constant. This permits
two-point comparison even for the repeated slots of a fourth moment. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Deformation

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff
open Shear.Fusion (transport transport_apply)
open Metric

private theorem plateau (L : ℝ) (hL : 0 < L) :
    ∃ (W : RealTest) (b : ℝ), Score.Window W ∧ 0 < b ∧ ∀ z, ‖z‖ ≤ L → W z = b := by
  let χ : ContDiffBump (0 : Point 2) := ⟨L, L + 1, hL, lt_add_one _⟩
  let W : RealTest :=
    χ.hasCompactSupport_normed.toSchwartzMap (χ.contDiff_normed (μ := volume))
  refine ⟨W, 1 / (∫ z, χ z), ⟨χ.hasCompactSupport_normed, χ.nonneg_normed, χ.integral_normed⟩,
    div_pos one_pos χ.integral_pos, ?_⟩
  intro z hz
  change χ.normed volume z = _
  rw [χ.normed_def, χ.one_of_mem_closedBall (mem_closedBall.mpr (by rwa [dist_zero_right]))]

theorem Change.Pulls.ne_zero {F : Change} {f u : RealTest}
    (hu : F.Pulls f u) (hf : f ≠ 0) : u ≠ 0 := by
  intro he
  apply hf
  apply SchwartzMap.ext
  intro x
  have hz := hu (F.φ x)
  rw [he, zero_apply, F.φ.symm_apply_apply] at hz
  exact (mul_eq_zero.mp hz.symm).resolve_left (F.weight_pos _).ne'

/-- A profile in the unit ball stays within distance s of its center
after translation and dilation. -/
theorem transport_near {t : RealTest} {s : ℝ} {q y : Point 2} (hs : 0 < s)
    (ht : ∀ z ∈ tsupport ⇑t, ‖z‖ ≤ 1) (hy : y ∈ tsupport ⇑(transport q hs t)) :
    dist y q ≤ s := by
  have h := ht _ (Strain.transport_support hs hy)
  rwa [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs).le,
    inv_mul_le_iff₀ hs, mul_one, ← dist_eq_norm] at h

/-- The constants and the single unit-mass envelope are chosen before
the centers and the scale. The change can reverse orientation. -/
theorem Change.envelope (F : Change) (p : Point 2) {f g : RealTest}
    (hf : ∀ z ∈ tsupport ⇑f, ‖z‖ ≤ 1) (hg : ∀ z ∈ tsupport ⇑g, ‖z‖ ≤ 1) :
    ∃ (W : RealTest) (B : ℝ), Score.Window W ∧ 0 < B ∧
      ∀ t : RealTest, t = f ∨ t = g → ∀ q : Point 2, dist q p < 1 / 2 →
      ∀ (s : ℝ) (hs : 0 < s), s < 1 / 2 →
        (∀ y, transport q hs t y ≤ B * transport q hs W y) ∧
        (∀ u, F.Pulls (transport q hs t) u → ∀ y, u y ≤ B * transport (F.φ q) hs W y) := by
  have hc := isCompact_closedBall p 1
  obtain ⟨L,hL⟩ := F.smooth.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall p 1) hc
  obtain ⟨b,hb⟩ := hc.exists_bound_of_continuousOn
    (F.weight_smooth.continuous.comp F.φ.continuous).continuousOn
  let H := max 1 b
  have hH : 1 ≤ H := le_max_left _ _
  let M := max (SchwartzMap.seminorm ℝ 0 0 f) (SchwartzMap.seminorm ℝ 0 0 g) + 1
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨W,a,hW,ha,hw⟩ := plateau ((L : ℝ) + 1) (by positivity)
  let B := H * M / a
  have hB : 0 < B := div_pos (mul_pos (one_pos.trans_le hH) hM) ha
  refine ⟨W,B,hW,hB,?_⟩
  intro t ht q hq s hs hs'
  have hsupport : ∀ z ∈ tsupport ⇑t, ‖z‖ ≤ 1 := by rcases ht with rfl | rfl <;> assumption
  have htM (z : Point 2) : t z ≤ M := by
    refine ((le_abs_self _).trans (SchwartzMap.norm_le_seminorm ℝ t z)).trans ?_
    exact le_trans (by rcases ht with rfl | rfl; exact le_max_left _ _; exact le_max_right _ _)
      (le_add_of_nonneg_right zero_le_one : _ ≤ M)
  have nonneg (x y : Point 2) : 0 ≤ B * transport x hs W y :=
    mul_nonneg hB.le ((hW.positive x hs).2 y)
  have bound (x y z : Point 2) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ H)
      (hxy : ‖s⁻¹ • (y - x)‖ ≤ (L : ℝ) + 1) :
      r * ((s ^ 3)⁻¹ * t z) ≤ B * transport x hs W y := by
    rw [transport_apply, hw _ hxy, mul_left_comm B, show B * a = H * M from div_mul_cancel₀ _ ha.ne',
      mul_left_comm r]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (htM z) hr).trans (mul_le_mul_of_nonneg_right hr' hM.le))
      (by positivity)
  constructor
  · intro y
    by_cases hz : transport q hs t y = 0
    · exact hz.trans_le (nonneg q y)
    have hy := hsupport _ (Strain.transport_support hs (subset_tsupport _ hz))
    rw [transport_apply, ← one_mul ((s ^ 3)⁻¹ * _)]
    exact bound q y _ 1 zero_le_one hH (hy.trans (le_add_of_nonneg_left L.coe_nonneg))
  intro u hu y
  by_cases hz : u y = 0
  · exact hz.trans_le (nonneg _ y)
  have hd := transport_near hs hsupport (Set.mem_preimage.mp (hu.support (subset_tsupport _ hz)))
  have hx : F.φ.symm y ∈ closedBall p 1 := mem_closedBall.mpr
    ((dist_triangle _ q _).trans (by linarith only [hd,hq,hs']))
  have hw' : F.weight y ≤ H := by
    have ht' := hb _ hx
    rw [Function.comp_apply, F.φ.apply_symm_apply, Real.norm_eq_abs] at ht'
    exact ((le_abs_self _).trans ht').trans (le_max_right _ _)
  have hdist := (hL.dist_le_mul _ hx q (mem_closedBall.mpr (by linarith only [hq]))).trans
    (mul_le_mul_of_nonneg_left hd L.coe_nonneg)
  rw [F.φ.apply_symm_apply] at hdist
  rw [hu, transport_apply]
  apply bound _ _ _ _ (F.weight_pos _).le hw'
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs).le, inv_mul_le_iff₀ hs, ← dist_eq_norm]
  rw [mul_comm (L : ℝ)] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hs.le)

end StressTensor.IsingIII.Deformation
end
