module

public import UniqueCFT.Lattice.Observation.CellSeparation
public import UniqueCFT.Observation.CellLimit
public import UniqueCFT.Observation.MaskParameterGrid

/-! Physical supports and symmetries for each reading of a masked grid.
The fields below are statements about locality, parity and independent
noise. No decay estimate is postulated for any covariance. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling

open MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D Sampling Mixing

/-- Spatial center, in observation coordinates. -/
def gridCenter (N : ℕ) (p : Position) : Space := center (width N p.1) p.2

variable {N M K : ℕ} {s : Scale} {r : ℝ} {x : Space}

theorem norm_le_of_mem_cube (hx : x ∈ cube r) : ‖x‖ ≤ r := by
  have hp := hx 0
  apply (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ r)).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨(hx i).1, (hx i).2.le⟩

theorem le_norm_of_notMem_cube (hx : x ∉ cube r) : r ≤ ‖x‖ := by
  by_contra! h
  refine hx fun i => ?_
  have hi := (norm_le_pi_norm x i).trans_lt h
  rw [Real.norm_eq_abs, abs_lt] at hi
  exact ⟨hi.1.le, hi.2⟩

theorem gridCenter_core (hN : 0 < N) (p : ↥(grid N K)) (hp : p.val.1 = 0) :
    ‖gridCenter N p‖ ≤ 1 := by
  have h : gridCenter N p ∈ region p.val.1 :=
    tile_subset_region hN (mem_grid.mp p.property).2 (center_mem_tile (width_pos hN _) _)
  rw [hp] at h
  exact norm_le_of_mem_cube h

theorem gridCenter_outer (hN : 0 < N) (p : ↥(grid N K)) (hp : 0 < p.val.1) :
    layerRadius (p.val.1 - 1) ≤ ‖gridCenter N p‖ := by
  have h : gridCenter N p ∈ region p.val.1 :=
    tile_subset_region hN (mem_grid.mp p.property).2 (center_mem_tile (width_pos hN _) _)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [hk, region] at h
  rw [hk]
  exact le_norm_of_notMem_cube h.2

theorem window_eq_closedBall (hN : s.N = N) (hM : s.M = M) (p : Position) :
    Window (width N p.1) M p.2 =
      Metric.closedBall (gridCenter N p) (layerRadius (p.1 - 1) * s.ratio) := by
  have h : (M : ℝ) * width N p.1 = layerRadius (p.1 - 1) * s.ratio := by
    rw [width_eq_scale hN, Scale.ratio, hM]
    ring
  have hb : 0 ≤ layerRadius (p.1 - 1) * s.ratio :=
    mul_nonneg (zero_le_one.trans (layerRadius_one_le _)) s.ratio_pos.le
  ext y
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hb]
  simp only [Window, Set.mem_ofPred_eq, h, gridCenter, Pi.sub_apply, Real.norm_eq_abs]

namespace MaskedContrast

variable {W : Type*} [MeasurableSpace W] {a : ℝ}

/-- The noise is averaged at fixed infinite-volume spin configuration.
Only the central test and its exterior truncations enter the estimates. -/
structure Locality (D : MaskedContrast N M K (SpinConfiguration × W)) (s : Scale)
    (P : Grid a) (γ : Measure W) (F : SpinConfiguration × W → ℝ)
    (G : Position → ℝ → SpinConfiguration × W → ℝ) (C : ℝ) : Prop where
  central : Reads P (Metric.closedBall 0 (1/2)) (noiseMean γ (fun x => Real.cos (F x)))
  centralEven : SpinEven (noiseMean γ (fun x => Real.cos (F x)))
  boundary : Reads P (gridMask N M K).boundary (noiseMean γ (D.full (gridMask N M K).boundary))
  boundaryNoise : ∀ σ, IndepFun (fun w => D.full (gridMask N M K).boundary (σ, w))
    (fun w => Real.cos (F (σ, w))) γ
  window : ∀ p : ↥(grid N K), p.val ∉ frozen N M K →
    Reads P (Window (width N p.val.1) M p.val.2) (noiseMean γ (D.correctedIncrement p))
  even : ∀ p : ↥(grid N K), p.val ∉ frozen N M K → SpinEven (noiseMean γ (D.correctedIncrement p))
  reflection : ∀ p : ↥(grid N K), p.val.2 ∈ ordinary N M p.val.1 →
    ∃ j, ∀ σ, noiseMean γ (D.correctedIncrement p)
      (σ ∘ siteReflection (P.site (gridCenter N p)) j) = -noiseMean γ (D.correctedIncrement p) σ
  shell : ∀ p : ↥(grid N K), p.val ∉ frozen N M K → p.val.1 = 0 →
    ∀ u, s.TestRadius u → C * s.ratio ≤ u → u ≤ 1 →
    ReadsExterior P (gridCenter N p) u
      (noiseMean γ (fun x => Real.cos (G p u x) - Real.cos (G p (2 * u) x)))
  shellNoise : ∀ p : ↥(grid N K), p.val ∉ frozen N M K → p.val.1 = 0 →
    ∀ u, s.TestRadius u → C * s.ratio ≤ u → u ≤ 1 →
    ∀ σ, IndepFun (fun w => D.correctedIncrement p (σ, w))
      (fun w => Real.cos (G p u (σ, w)) - Real.cos (G p (2 * u) (σ, w))) γ
  outerNoise : ∀ p : ↥(grid N K), p.val ∉ frozen N M K → 0 < p.val.1 →
    ∀ σ, IndepFun (fun w => D.correctedIncrement p (σ, w)) (fun w => Real.cos (F (σ, w))) γ

variable {D : MaskedContrast N M K (SpinConfiguration × W)} {P : Grid a}
    {γ : Measure W} {F : SpinConfiguration × W → ℝ}
    {G : Position → ℝ → SpinConfiguration × W → ℝ} {C : ℝ}

theorem Locality.channel (h : D.Locality s P γ F G C) (p : ↥(grid N K)) :
    ReflectionChannel (P.site (gridCenter N p))
      (noiseMean γ (D.correctedIncrement p)) (reflectionGain N M p) := by
  by_cases ho : p.val.2 ∈ ordinary N M p.val.1
  · exact Or.inr ⟨reflectionGain_ordinary ho, h.reflection p ho⟩
  · exact Or.inl (ite_eq_right ho)

theorem Locality.exterior (h : D.Locality s P γ F G C)
    (hN : 0 < N) (hM : 4 * M ≤ N) (hL : layerRadius K = s.L) :
    ReadsExterior P 0 (s.L / 2) (noiseMean γ (D.full (gridMask N M K).boundary)) := by
  refine ⟨s.L, h.boundary.mono ?_⟩
  intro y hy
  obtain ⟨hi, ho⟩ := gridMask_boundary_subset hN hM K hy
  rw [Set.mem_ofPred_eq, dist_zero_right, ← hL]
  exact ⟨norm_le_of_mem_cube hi, le_norm_of_notMem_cube ho⟩

end MaskedContrast
end UniqueCFT.Observation.Tiling
end
