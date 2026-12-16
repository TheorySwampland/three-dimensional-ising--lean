module

public import UniqueCFT.Conformal.ObservationBoundRangeLayer
public import UniqueCFT.Conformal.ObservationBoundRangeGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The lattice annulus used to compare the full and restricted observations
around an arbitrary physical tile. Its inner radius is one sixty-fourth
of the window radius, rounded down on the all-even sampling grid.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Sampling Tiling Deformation
open QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    {c : G.CellIndex} {x : Space}


variable (G)

def bandLength (n : ℕ) (c : G.CellIndex) : ℝ :=
  G.chartWidth c * (G.m n : ℝ)

def bandWidth (n : ℕ) (c : G.CellIndex) : ℕ :=
  ⌊s.M * G.bandLength n c / 64⌋₊

def bandOrigin (n : ℕ) (c : G.CellIndex) (j : Fin 3) : Site :=
  (G.sampler n).site (specialMap (timeParameter (signedStep s.h j)) (G.centerAt c))

theorem tendsto_bandLength (c : G.CellIndex) :
    Tendsto (fun n => G.bandLength n c) atTop atTop :=
  (tendsto_natCast_atTop_atTop.comp G.large).const_mul_atTop (G.chartWidth_pos c)

theorem bandLength_pos (n : ℕ) (c : G.CellIndex) : 0 < G.bandLength n c :=
  mul_pos (G.chartWidth_pos c) (Nat.cast_pos.mpr (G.positive n))

variable {G} {n : ℕ}

/-- Integer and physical margins used by the band argument. -/
structure BandScale (G : AlignedGrid ν p μ Δ f s) (n : ℕ) (c : G.CellIndex) : Prop where
  unit : 1 ≤ G.bandLength n c
  inner : 4 * G.bandLength n c + 2 ≤ G.bandWidth n c
  outer : 8 * (5 * (G.bandWidth n c : ℝ) + 2) + 16 ≤ s.M * G.bandLength n c
  ratio : s.M * G.bandLength n c ≤ 128 * G.bandWidth n c

theorem eventually_bandScale (G : AlignedGrid ν p μ Δ f s) (c : G.CellIndex)
    (hM : 512 ≤ s.M) : ∀ᶠ n in atTop, G.BandScale n c := by
  filter_upwards [(G.tendsto_bandLength c).eventually (eventually_ge_atTop 1)] with n hn
  have h₀ : 1 ≤ G.bandLength n c := hn
  have hp := G.bandLength_pos n c
  have hm := mul_le_mul_of_nonneg_right hM hp.le
  have hu : (G.bandWidth n c : ℝ) ≤ s.M * G.bandLength n c / 64 :=
    Nat.floor_le (by have := s.M_pos; positivity)
  have hl : s.M * G.bandLength n c / 64 < (G.bandWidth n c : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  exact ⟨h₀, by linarith only [hm, hl, h₀], by linarith only [hu, hm, h₀],
    by linarith only [hm, hl, h₀]⟩

namespace BandScale

variable (hs : G.BandScale n c)
include hs

theorem length_le : G.bandLength n c ≤ G.bandWidth n c :=
  by linarith only [hs.unit, hs.inner]

theorem width_pos : 0 < G.bandWidth n c :=
  Nat.cast_pos.mp (lt_of_lt_of_le (G.bandLength_pos _ _) hs.length_le)

theorem outer_scale :
    8 * (2 * (G.m n : ℝ)⁻¹ + (G.m n : ℝ)⁻¹ * (5 * G.bandWidth n c)) +
      16 * (G.m n : ℝ)⁻¹ ≤ (G.M : ℝ) * G.chartWidth c := by
  have hm : 0 < (G.m n : ℝ) := Nat.cast_pos.mpr (G.positive n)
  rw [← G.width]
  calc
    _ = (G.m n : ℝ)⁻¹ * (8 * (5 * G.bandWidth n c + 2) + 16) := by ring
    _ ≤ _ := (inv_mul_le_iff₀ hm).mpr (hs.outer.trans_eq (by unfold bandLength; ring))

theorem inner_scale :
    2 * (G.m n : ℝ)⁻¹ + 4 * G.chartWidth c ≤
      (G.m n : ℝ)⁻¹ * (G.bandWidth n c : ℝ) := by
  have hm : 0 < (G.m n : ℝ) := Nat.cast_pos.mpr (G.positive n)
  rw [le_inv_mul_iff₀ hm]
  refine le_trans (le_of_eq ?_) hs.inner
  unfold bandLength
  field_simp
  ring

end BandScale

theorem sampled_dist {a : ℝ} (P : Grid a) (ha : 0 < a) (x y : Point 2) :
    a * (latticeRadius (P.site x - P.site y) : ℝ) ≤ 2 * a + dist x y ∧
    dist x y ≤ 2 * a + a * (latticeRadius (P.site x - P.site y) : ℝ) := by
  have hP (x : Point 2) : dist (latticePoint a (P.site x)) x ≤ a := by
    rw [dist_eq_norm]; exact P.close x
  rw [← site_distance ha]
  constructor
  · have h := dist_triangle (latticePoint a (P.site x)) y (latticePoint a (P.site y))
    rw [dist_comm y] at h
    linarith only [h, hP x, hP y, dist_triangle (latticePoint a (P.site x)) x y]
  · have h := dist_triangle x (latticePoint a (P.site x)) y
    rw [dist_comm x (latticePoint a (P.site x))] at h
    linarith only [h, hP x, hP y,
      dist_triangle (latticePoint a (P.site x)) (latticePoint a (P.site y)) y]

theorem time_map_dist {h R : ℝ} {x y : Point 2} (hR : 0 ≤ R)
    (hh : |h| * R ≤ 1 / 8) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    dist (specialMap (timeParameter h) x) (specialMap (timeParameter h) y) ≤ 8 * dist x y ∧
    dist x y ≤ 8 * dist (specialMap (timeParameter h) x) (specialMap (timeParameter h) y) := by
  have h₀ (x : Point 2) : specialDenom 0 x = 1 := by simp [specialDenom, sqLength]
  have e (x : Point 2) : specialMap 0 x = x := by simp [specialMap, h₀]
  obtain ⟨hx₁, hx₂⟩ := time_denominator_bounds hR hh hx
  obtain ⟨hy₁, hy₂⟩ := time_denominator_bounds hR hh hy
  constructor
  · simpa only [e] using specialMap_distance_le
      (by rw [h₀]; norm_num : 0 < specialDenom 0 x)
      (by rw [h₀]; norm_num : 0 < specialDenom 0 y)
      (by rw [h₀]; norm_num) (by rw [h₀]; norm_num) hx₁ hy₁
  · simpa only [e] using specialMap_distance_le
      (lt_of_lt_of_le (by norm_num) hx₁) (lt_of_lt_of_le (by norm_num) hy₁) hx₂ hy₂
      (by rw [h₀]; norm_num : 1 / 2 ≤ specialDenom 0 x)
      (by rw [h₀]; norm_num : 1 / 2 ≤ specialDenom 0 y)


end UniqueCFT.Observation.Spin.AlignedGrid
end
