module

public import UniqueCFT.Conformal.Deformation.Stage
public import UniqueCFT.Conformal.Deformation.PartitionChart

/-! Uniform control of the refined paths in the actual observation box
and on every recentered chart. The larger boxes include the images of
all possible inputs to an individual patch before the change of map. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid

open QFTInfra.Foundation QFTModel.Ising3D Tiling Deformation

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} (G : AlignedGrid ν p μ Δ f s)
    {k : ℕ} {b c x : Point 2}

theorem fullStage_regular (hk : 8 ≤ k) (hs : s.N * s.L * s.h < refinementThreshold k)
    (hb : ‖b‖ ≤ 2 * s.h) (hc : ‖c‖ ≤ 2 * s.h) (t : ℕ) :
    RegularStage (3 * s.L) 0 b c (G.fullStage k t) := by
  have h : 40000 * overlapBound * ((k * G.N : ℕ) * (1 : ℝ) * 2 ^ G.K * s.h) < 1 := by
    apply refinement_small (by omega : 0 < k) hs
    rw [Nat.cast_mul, ← G.mesh, mul_one, show (2 : ℝ)^G.K = s.L from G.radius]
    have hn := s.N_pos
    have hh := s.hh
    have hl := s.L_pos
    linarith only [show 0 ≤ (k : ℝ) * s.N * s.L * s.h by positivity]
  have he := regularStage (hk.trans (Nat.le_mul_of_pos_right k G.N_pos)) zero_lt_one
    s.hh.le 0 t hb hc h
  rw [mul_one, show (2 : ℝ)^G.K = s.L from G.radius] at he
  exact he

theorem dose_radius (hx : G.dose x ≠ 0) : ‖x - 0‖ ≤ s.L := by
  have ha : x ∈ Metric.closedBall 0 s.L := by
    by_contra hn
    exact hx (G.compactDose.outside x hn)
  rwa [← dist_eq_norm, ← Metric.mem_closedBall]

theorem fullStage_covers (hk : 8 ≤ k) (hs : s.N * s.L * s.h < refinementThreshold k)
    (hb : ‖b‖ ≤ 2 * s.h) (hc : ‖c‖ ≤ 2 * s.h) (t n : ℕ) (hx : G.dose x ≠ 0) :
    (G.sampler n).site (patchMap 0 b c (G.fullStage k t) x) ∈ G.sites n := by
  have hl := s.L_pos
  have hr := G.dose_radius hx
  have he := (G.fullStage_regular hk hs hb hc t).map_le (hr.trans (by linarith))
  rw [sub_zero] at he
  apply G.cover n
  linarith only [hr, hl, he]

theorem chartWindow_radius (c : G.CellIndex) (hx : x ∈ G.chartWindow c) :
    ‖x - G.centerAt c‖ ≤ G.chartScale c / 2 := by
  have hw := G.chartScale_pos c
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hi : |x i - G.centerAt c i| ≤ G.M * G.chartWidth c := hx i
  rw [← G.width] at hi
  rw [Pi.sub_apply, Real.norm_eq_abs, chartScale]
  linarith

namespace ChartBounds

variable {G} (hg : G.ChartBounds)
include hg

theorem chartStage_regular (hk : 8 ≤ k)
    (hs : s.M ^ 2 * s.L * s.h / s.N < refinementThreshold k)
    (q : G.CellIndex) (i j : Fin 5) (t : ℕ) :
    RegularStage (3 * G.chartScale q) (G.centerAt q)
      (G.chartParameter q i) (G.chartParameter q j) (G.chartStage k q t) := by
  have hN := (show 8 ≤ 2 * k by omega).trans (Nat.le_mul_of_pos_right _ G.M_pos)
  have he := regularStage (K := 0) hN (G.chartScale_pos q) s.hh.le (G.centerAt q) t
    (hg.chartParameter_norm q i) (hg.chartParameter_norm q j) (G.chartStage_small hk q hs)
  rw [pow_zero, mul_one] at he
  exact he

theorem chartStage_covers (hk : 8 ≤ k)
    (hs : s.M ^ 2 * s.L * s.h / s.N < refinementThreshold k)
    (q : G.CellIndex) (i j : Fin 5) (t n : ℕ) (hx : x ∈ G.chartWindow q) :
    (G.sampler n).site (patchMap (G.centerAt q) (G.chartParameter q i) (G.chartParameter q j)
      (G.chartStage k q t) x) ∈ G.sites n := by
  have hl := s.L_pos
  have hh := G.chartScale_pos q
  have hr := G.chartWindow_radius q hx
  have he := (hg.chartStage_regular hk hs q i j t).map_le (hr.trans (by linarith))
  have hw : 2 * G.chartScale q ≤ s.L := by
    have hw' := hg.width_M_le q
    rw [← G.width] at hw'
    unfold chartScale
    linarith only [hw']
  apply G.cover n
  exact (norm_le_norm_sub_add _ (G.centerAt q)).trans
    (by linarith only [hr, hl, he, hw, G.centerAt_le q])

end ChartBounds
end UniqueCFT.Observation.Spin.AlignedGrid
end
