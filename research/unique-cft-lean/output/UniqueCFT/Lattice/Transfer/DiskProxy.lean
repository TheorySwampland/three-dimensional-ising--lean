module

public import UniqueCFT.Lattice.Transfer.CriticalProxy
public import UniqueCFT.Lattice.Transfer.ProxyDirection
public import UniqueCFT.Lattice.Strip.Window.GermVolume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Localizing an insertion supported in a physical disk

The inner lattice cut has physical radius tending to 4h. A magnetic
report occupies the annulus from 4h to 6h. Every test above the plane
and outside radius 7h is an admissible far test.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Transfer

open Filter Metric Narrow.Germ
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StripWindow.Likelihood
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius translationSite norm_latticePoint_translationSite_sub_le)
open scoped Topology

def farAbove (z : ℂ) (h : ℝ) : Set Sharp.Position :=
  {w | 0 < w 0 ∧ 7*h ≤ dist w (Coupling.planeLift z)}

def proxyBall (z : ℂ) (h : ℝ) := ball (Coupling.planeLift z) (6*h)

namespace Disk

variable {a : ℕ → ℝ} {z : ℂ} {h b D : ℝ} {i : PlaneSite}

def center (b : ℝ) (z : ℂ) : PlaneSite :=
  ![translationSite b (lift z) 1, translationSite b (lift z) 2]

def radius (b h : ℝ) : ℕ := ⌊2 * h / b⌋₊

def inside (a : ℕ → ℝ) (z : ℂ) (h : ℝ) (n : ℕ) :=
  nearCube (center (a n) z) (radius (a n) h)

def outside (a : ℕ → ℝ) (z : ℂ) (h : ℝ) (n : ℕ) :=
  upperOutside (center (a n) z) (radius (a n) h)

theorem center_embed (b : ℝ) (z : ℂ) :
    planeEmbed (center b z) = translationSite b (lift z) := by
  funext i
  fin_cases i
  · simp [planeEmbed, translationSite, lift]
  · rfl
  · rfl

theorem center_close (hb : 0 < b) (z : ℂ) :
    dist (latticePoint b (planeEmbed (center b z))) (lift z) ≤ b := by
  rw [center_embed, dist_eq_norm]
  exact norm_latticePoint_translationSite_sub_le hb _

theorem radius_limit (ha : IsVanishingMesh a) (hh : 0 < h) :
    Tendsto (fun n => a n * (radius (a n) h : ℝ)) atTop (𝓝 (2*h)) :=
  tendsto_floor_distance ha (by positivity) tendsto_const_nhds

theorem lift_planar (b : ℝ) (i : PlaneSite) :
    lift (planarPoint b i) = latticePoint b (planeEmbed i) := by
  rw [← lifted_planePoint, lift_planePoint (x := planeEmbed i) _ rfl]

theorem site_close (hi : planarPoint b i ∈ closedBall z h) :
    dist (latticePoint b (planeEmbed i)) (lift z) ≤ h := by
  rw [← lift_planar]
  exact (lift_distance _ _).trans (mem_closedBall.mp hi)

theorem radius_le (hb : 0 < b) (hs : b ≤ h) (hi : planarPoint b i ∈ closedBall z h) :
    latticeRadius (planeEmbed i - planeEmbed (center b z)) ≤ radius b h := by
  apply Nat.le_floor
  rw [le_div_iff₀' hb, ← Observation.site_distance hb]
  exact (dist_triangle _ (lift z) _).trans (by
    rw [dist_comm (lift z)]
    linarith only [site_close hi, center_close hb z, hs])

theorem far_le (hb : 0 < b) (hs : b ≤ h) {j : Site} (hj : latticePoint b j ∈ farAbove z h) :
    upperOutside (center b z) (radius b h) j ∧
      3 * radius b h ≤ latticeRadius (j - planeEmbed (center b z)) := by
  have hp : 0 < b * (j 0 : ℝ) := hj.1
  have ht : 0 < j 0 := by exact_mod_cast pos_of_mul_pos_right hp hb.le
  have hn : b * (radius b h : ℝ) ≤ 2 * h :=
    (le_div_iff₀' hb).mp (Nat.floor_le (div_nonneg (by linarith) hb.le))
  have hd : 7*h ≤ dist (latticePoint b j) (lift z) := hj.2
  have h : 3 * radius b h ≤ latticeRadius (j - planeEmbed (center b z)) := by
    apply (Nat.cast_le (α := ℝ)).mp
    apply (mul_le_mul_iff_right₀ hb).mp
    rw [← Observation.site_distance hb, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hs, center_close hb z, hn, hd,
      dist_triangle (latticePoint b j) (latticePoint b (planeEmbed (center b z))) (lift z)]
  exact ⟨⟨ht, by omega⟩, h⟩

def zone (ha : IsVanishingMesh a) (z : ℂ) (hh : 0 < h) :
    LocalZone a (inside a z h) (outside a z h) (proxyBall z h) (farAbove z h) where
  center := lift z
  o n := planeEmbed (center (a n) z)
  r n := 2 * radius (a n) h
  R n := 3 * radius (a n) h
  x := 2 * (2*h)
  y := 3 * (2*h)
  inside w _ hw := mem_ball.mpr (hw.trans_eq (by ring))
  ho := by simpa only [center_embed] using rounded_center ha (lift z)
  hx := by positivity
  hy := by linarith
  hr := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_left_comm (a _) (2 : ℝ)] using
      (radius_limit ha hh).const_mul 2
  hR := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_left_comm (a _) (3 : ℝ)] using
      (radius_limit ha hh).const_mul 3
  hi := .of_forall fun _ _ hi => mem_nearCube.mp hi
  he := (ha.2.eventually_le_const hh).mono fun n hn _ hj => far_le (ha.1 n) hn hj

theorem exhaustion_gap {V : ℕ → Finset PlaneSite} (ha : IsVanishingMesh a)
    (hv : StripWindow.Germ.Exhausts a V) (D : ℝ) (z : ℂ) (h : ℝ) :
    ∀ᶠ n in atTop, ∀ i : PlaneSite, planarPoint (a n) i ∈ closedBall z h →
      ∀ j : PlaneSite, j ∉ V n →
      D ≤ a n * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * D + h + dist z 0)
  filter_upwards [hv m] with n hn
  intro i hi j hj
  by_contra! hd
  apply hj
  apply hn
  apply mem_closedBall.mpr
  have he := dist_of_lift (planarPoint (a n) j) (planarPoint (a n) i)
  rw [lift_planar, lift_planar, Observation.site_distance (ha.1 n)] at he
  linarith only [hm, he, hd, mem_closedBall.mp hi, dist_triangle (planarPoint (a n) j)
    (planarPoint (a n) i) (0 : ℂ), dist_triangle (planarPoint (a n) i) z (0 : ℂ)]

end Disk
end UniqueCFT.Transfer
end
