module

public import UniqueCFT.Lattice.Report.TileApproximation
import UniqueCFT.Lattice.Observation.CellSupport
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith

/-! A fixed physical annulus between two concentric cubes. Uniform
lattice estimates use one positive margin independent of the mesh. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Annulus

open Filter Metric Bornology Sharp QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius box_card_cast mem_box_iff_latticeRadius_le)
open scoped Classical Topology

def radius (r a : ℝ) := ⌊r / a⌋₊

def core (r a : ℝ) := box (radius r a)

def zone (r R a : ℝ) := core R a \ core r a

def band (r R d : ℝ) : Set Position :=
  {x | r + d / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ R - d / 2}

theorem band_bounded (r R d : ℝ) : IsBounded (band r R d) :=
  (isBounded_closedBall (x := (0 : Position)) (r := R - d / 2)).subset
    fun _ hx => mem_closedBall.mpr (by rw [dist_zero_right]; exact hx.2)

variable {a h r R d : ℝ} {k : ℕ} {j : Site}

theorem scaled_radius (ha : 0 < a) (hr : 0 < r) :
    r - a ≤ a * radius r a ∧ a * radius r a ≤ r := by
  have ht := (div_lt_iff₀' ha).mp (Nat.lt_floor_add_one (r / a))
  refine ⟨?_, (le_div_iff₀' ha).mp (Nat.floor_le (div_nonneg hr.le ha.le))⟩
  unfold radius
  linarith

theorem mem_core : j ∈ core r a ↔ latticeRadius j ≤ radius r a :=
  mem_box_iff_latticeRadius_le

theorem physical_norm (ha : 0 < a) (j : Site) :
    ‖latticePoint a j‖ = a * (latticeRadius j : ℝ) := by
  have h₀ : latticePoint a 0 = 0 := by ext; simp [latticePoint]
  simpa only [h₀, dist_zero_right, sub_zero] using Observation.site_distance ha j 0

theorem mem_core_iff (ha : 0 < a) (hr : 0 < r) :
    j ∈ core r a ↔ ‖latticePoint a j‖ ≤ r := by
  rw [physical_norm ha, mem_core, radius, Nat.le_floor_iff (by positivity), le_div_iff₀' ha]

theorem core_mono (ha : 0 < a) (h : r ≤ R) : core r a ⊆ core R a :=
  fun _ hx => mem_core.mpr ((mem_core.mp hx).trans
    (Nat.floor_mono (div_le_div_of_nonneg_right h ha.le)))

theorem radius_diverges (hr : 0 < r) : Tendsto (radius r) (𝓝[>] 0) atTop := by
  unfold radius
  simp only [div_eq_mul_inv]
  exact tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hr)

theorem exists_ratio (hR : 0 < R) (hd : 0 < d) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), radius R a ≤ k * radius d a := by
  obtain ⟨k, hk⟩ := exists_nat_gt (R / (d / 2))
  have hk' : 0 < (k : ℝ) := lt_trans (by positivity) hk
  refine ⟨k, Nat.cast_pos.mp hk', ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds (half_pos hd))] with a ha hb
  change 0 < a at ha
  apply (Nat.cast_le (α := ℝ)).mp
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [Nat.cast_mul, mul_left_comm]
  exact (scaled_radius ha hR).2.trans (((div_lt_iff₀ (half_pos hd)).mp hk).le.trans
    (mul_le_mul_of_nonneg_left (by linarith only [hb, (scaled_radius ha hd).1]) hk'.le))

theorem radius_room (ha : 0 < a) (hr : 0 < r) (hd : 0 < d) (hm : r + 5 * d ≤ R)
    (hb : a ≤ d) : radius r a + 4 * radius d a ≤ radius R a := by
  have hR : 0 < R := by linarith
  apply (Nat.cast_le (α := ℝ)).mp
  apply (mul_le_mul_iff_right₀ ha).mp
  push_cast
  linarith only [(scaled_radius ha hr).2, (scaled_radius ha hd).2, (scaled_radius ha hR).1, hm, hb]

theorem band_covers (ha : 0 < a) (hr : 0 < r) (hR : 0 < R) (hd : 0 < d)
    (hb : a ≤ d / 4) (hh : 0 < h)
    (hi : radius r a + radius d a ≤ latticeRadius j)
    (ho : latticeRadius j + radius d a ≤ radius R a) :
    j ∈ sensed (tileSet (band_bounded r R d) hh) a h := by
  apply sensed_cover _ ha hh
  have hx := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hi) ha.le
  have hy := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr ho) ha.le
  rw [Nat.cast_add] at hx hy
  show r + d / 2 ≤ ‖latticePoint a j‖ ∧ ‖latticePoint a j‖ ≤ R - d / 2
  rw [physical_norm ha]
  constructor <;> linarith only [hx, hy, hb, hd, (scaled_radius ha hr).1,
    (scaled_radius ha hR).2, (scaled_radius ha hd).1]

theorem band_inside (ha : 0 < a) (hr : 0 < r) (hR : 0 < R) (hh : 0 < h)
    (hw : h ≤ d / 4) :
    sensed (tileSet (band_bounded r R d) hh) a h ⊆ zone r R a := by
  intro i hi
  obtain ⟨x, hx, he⟩ := sensed_near (band_bounded r R d) ha hh hi
  rw [zone, Finset.mem_sdiff, mem_core_iff ha hr, mem_core_iff ha hR]
  have ht := abs_le.mp ((abs_norm_sub_norm_le _ _).trans ((dist_eq_norm _ _).symm.le.trans he))
  constructor <;> linarith only [hh, hw, ht.1, ht.2, hx.1, hx.2]

theorem card_le {T : Finset Site} {n : ℕ} (hn : 1 ≤ (n : ℝ)) (ht : T ⊆ box n) :
    (Fintype.card ↥T : ℝ) ≤ 27 * (n : ℝ)^3 := by
  rw [Fintype.card_coe]
  refine (Nat.cast_le.mpr (Finset.card_le_card ht)).trans ((box_card_cast n).le.trans ?_)
  exact (pow_le_pow_left₀ (by positivity) (show 2 * (n : ℝ) + 1 ≤ 3 * n by linarith) 3).trans_eq
    (by ring)

end UniqueCFT.Report.Annulus
end
