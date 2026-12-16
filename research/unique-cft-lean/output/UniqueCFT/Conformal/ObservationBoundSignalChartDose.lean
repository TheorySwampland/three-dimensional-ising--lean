module

public import UniqueCFT.Conformal.ObservationBoundSignalFiber
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The concrete centered chart has bounded image, bounded strength and
a regular inverse Jacobian on the whole local observation window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Tiling Sampling Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius axialCorrelation)

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
  {Δ : ℝ} {f : RealTest} {s : Scale} (G : AlignedGrid ν p μ Δ f s)

def chartWeight (c : G.CellIndex) (j : Fin 5) (x : Space) : ℝ :=
  G.dose x * centeredDenom (G.centerAt c) (G.chartParameter c j) x ^ (-Δ)

def chartIndex (n : ℕ) (c : G.CellIndex) (j : Fin 5) (x : Space) : Site :=
  (G.sampler n).site (centeredMap (G.centerAt c) (G.chartParameter c j) x)

namespace ChartBounds

variable {G} (hg : G.ChartBounds)

theorem local_fibers (n : ℕ) (c : G.CellIndex) (j : Fin 5) :
    OnFibers (G.chartIndex n c j)
      (fun x => (normalization ν p (G.m n : ℝ)⁻¹)⁻¹ * G.chartWeight c j x)
      (hg.localSite n c j) :=
  hg.localSite_ae n c j

theorem restricted_fibers (n : ℕ) (c : G.CellIndex) (j : Fin 3) :
    OnFibers (fun x => (G.sampler n).site (specialMap (timeParameter (signedStep s.h j)) x))
      (fun x => (normalization ν p (G.m n : ℝ)⁻¹)⁻¹ *
        (G.dose x * specialDenom (timeParameter (signedStep s.h j)) x ^ (-Δ)))
      (hg.restrictedSite n c j) :=
  hg.restrictedSite_ae n c j

include hg in
theorem chart_weight_bound (c : G.CellIndex) (j : Fin 5) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ G.chartWindow c,
      G.chartWeight c j x ^ 2 * centeredDenom (G.centerAt c) (G.chartParameter c j) x ^ 3 ≤ K := by
  let d := centeredDenom (G.centerAt c) (G.chartParameter c j)
  let W := fun x => (d x ^ (-Δ)) ^ 2 * d x ^ 3
  have hreg (x : Space) (hx : x ∈ G.chartWindow c) : 0 < d x :=
    lt_of_lt_of_le (by norm_num) (hg.regular c j hx).1
  have hc : Continuous d := by unfold d centeredDenom specialDenom sqLength dotProduct; fun_prop
  have hw : ContinuousOn W (G.chartWindow c) := by
    intro x hx
    exact (((hc.continuousAt.rpow_const (Or.inl (hreg x hx).ne')).pow 2).mul
      (hc.continuousAt.pow 3)).continuousWithinAt
  have hk : IsCompact (G.chartWindow c) := isCompact_window _ _ _
  obtain ⟨K, hK⟩ := hk.exists_bound_of_continuousOn hw
  obtain ⟨C, hC⟩ := G.compactDose.bounded
  refine ⟨max 1 (C ^ 2 * K), zero_lt_one.trans_le (le_max_left _ _), fun x hx => ?_⟩
  have hm : G.dose x ^ 2 ≤ C ^ 2 := sq_le_sq.mpr ((hC x).trans (le_abs_self _))
  have hw' : 0 ≤ W x := mul_nonneg (sq_nonneg _) (pow_nonneg (hreg x hx).le _)
  have hl := hK x hx
  rw [Real.norm_of_nonneg hw'] at hl
  rw [chartWeight, mul_pow, mul_assoc]
  exact (mul_le_mul hm hl hw' (sq_nonneg C)).trans (le_max_right _ _)

theorem local_site_distance (n : ℕ) (c : G.CellIndex) (j : Fin 5) (i k : ↥(G.sites n))
    (hi : hg.localSite n c j i ≠ 0) (hk : hg.localSite n c j k ≠ 0) :
    (latticeRadius (k.val - i.val) : ℝ) ≤ 2 * (1 + 3 * s.L) * (G.m n : ℝ) := by
  have hm : (1 : ℝ) ≤ G.m n := by exact_mod_cast G.positive n
  have hm₀ := zero_lt_one.trans_le hm
  have hmi : (G.m n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm
  have hb (z : ↥(G.sites n)) (hz : hg.localSite n c j z ≠ 0) :
      ‖latticePoint (G.m n : ℝ)⁻¹ z.val‖ ≤ (G.m n : ℝ)⁻¹ + 3 * s.L := by
    obtain ⟨x, hx, he⟩ := (hg.local_fibers n c j).active (measurableSet_cellWindow _ _ _) hz
    rw [← he]
    exact (norm_le_norm_sub_add _ _).trans
      (add_le_add ((G.sampler n).close _) (hg.regular c j hx).2)
  have h := dist_le_norm_add_norm (latticePoint (G.m n : ℝ)⁻¹ k.val)
    (latticePoint (G.m n : ℝ)⁻¹ i.val)
  rw [site_distance (inv_pos.mpr hm₀)] at h
  rw [mul_comm _ (G.m n : ℝ), ← inv_mul_le_iff₀ hm₀]
  exact h.trans (by linarith only [hb i hi, hb k hk, hmi])

theorem local_site_dose (n : ℕ) (c : G.CellIndex) (j : Fin 5) {K C : ℝ} (hK : 0 < K)
    (hw : ∀ x ∈ G.chartWindow c,
      G.chartWeight c j x ^ 2 * centeredDenom (G.centerAt c) (G.chartParameter c j) x ^ 3 ≤ K)
    (hC : 0 < C)
    (hn : axialCorrelation ν (G.m n) / normalization ν p (G.m n : ℝ)⁻¹ ^ 2 ≤ C)
    (i : ↥(G.sites n)) :
    ‖hg.localSite n c j i‖ ^ 2 ≤ 8 * K * C / Overlap.varianceScale ν (G.m n) := by
  let z := G.centerAt c
  let b := G.chartParameter c j
  let U := {y | (G.sampler n).site y = i.val}
  let m := (G.m n : ℝ)
  let N := (normalization ν p m⁻¹)⁻¹
  have hmp : 0 < m := Nat.cast_pos.mpr (G.positive _)
  have hv := Overlap.varianceScale_pos ν hmp
  by_cases hz : hg.localSite n c j i = 0
  · rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact div_nonneg (by positivity) hv.le
  have hW : IsCompact (G.chartWindow c) := isCompact_window _ _ _
  obtain ⟨x, _, he⟩ := (hg.local_fibers n c j).active hW.measurableSet hz
  have hvol : volume U = ENNReal.ofReal (2 / m) ^ 3 := by
    unfold U
    rw [← he]
    exact volume_evenGrid_fiber (G.positive n) (sampleLabel (G.m n) (centeredMap z b x))
  have hf : volume U ≠ ⊤ := by rw [hvol]; finiteness
  have hu : MeasurableSet U := (G.sampler n).measurable (measurableSet_singleton _)
  have hr (x : Space) (hx : x ∈ G.chartWindow c) : 0 < centeredDenom z b x :=
    lt_of_lt_of_le (by norm_num) (hg.regular c j hx).1
  have hw' (x : Space) (hx : x ∈ G.chartWindow c) :
      (N * G.chartWeight c j x) ^ 2 * centeredDenom z b x ^ 3 ≤ N ^ 2 * K := by
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw x hx) (sq_nonneg _)
  refine ((hg.local_fibers n c j).norm_sq i).trans_le ?_
  refine le_trans ?_ (show volume.real U * (N ^ 2 * K) ≤ _ from ?_)
  · have h := integral_centered_fiber_le hW hr (fun x => N * G.chartWeight c j x)
      (mul_nonneg (sq_nonneg N) hK.le) hw' U hu hf
    simpa only [Set.indicator, U, Set.mem_ofPred_eq] using! h
  · rw [measureReal_def, hvol, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
      le_div_iff₀ hv]
    unfold Overlap.varianceScale N m
    rw [Nat.floor_natCast]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 8 * K))
    rw [inv_pow, div_pow, div_eq_mul_inv (axialCorrelation ν _)]
    have := G.positive n
    apply le_of_eq
    field_simp
    ring

end ChartBounds
end UniqueCFT.Observation.Spin.AlignedGrid
end
