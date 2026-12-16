module

public import UniqueCFT.Conformal.ObservationBoundWindow
public import UniqueCFT.Lattice.Observation.CellSupport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The visibility radius of two sampled arrays under special conformal maps.
Both mesh rounding errors are kept. Bounds use the supremum distance on
the sampling grid and the squared Euclidean distance of the conformal map.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Sampling
open QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

private theorem sq_sub (x y : Point 2) :
    sqLength (x - y) = sqLength x + sqLength y - 2 * (x ⬝ᵥ y) := by
  simp only [sqLength, sub_dotProduct, dotProduct_sub, dotProduct_comm y x]
  ring

/-- The special conformal map changes squared distances by one denominator
at each endpoint. -/
theorem specialMap_distance_sq {b x y : Point 2}
    (hx : 0 < specialDenom b x) (hy : 0 < specialDenom b y) :
    sqLength (specialMap b x - specialMap b y) =
      sqLength (x - y) / (specialDenom b x * specialDenom b y) := by
  rw [sq_sub, sqLength_specialMap hx, sqLength_specialMap hy, sq_sub]
  simp only [specialMap, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    sub_dotProduct, dotProduct_sub, dotProduct_comm x b]
  field_simp
  simp only [specialDenom, sqLength]
  ring

private theorem dist_sq_le (x y : Point 2) : dist x y ^ 2 ≤ sqLength (x - y) := by
  rw [dist_eq_norm, ← radius_sq]
  have hr : 0 ≤ radius (x - y) := Real.sqrt_nonneg _
  refine pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg hr).mpr ?_) _
  intro i
  rw [Real.norm_eq_abs]
  apply le_of_sq_le_sq _ hr
  rw [sq_abs, radius_sq]
  exact Tiling.coord_sq_le _ i

private theorem sq_le_dist (x y : Point 2) : sqLength (x - y) ≤ 3 * dist x y ^ 2 := by
  rw [dist_eq_norm]
  exact sqLength_le_three fun i => norm_le_pi_norm (x - y) i

/-- Comparing two chart coordinates on a region where their local factors
are uniformly regular. -/
theorem specialMap_distance_le {b c x y : Point 2}
    (hbx : 0 < specialDenom b x) (hby : 0 < specialDenom b y)
    (hbx' : specialDenom b x ≤ 2) (hby' : specialDenom b y ≤ 2)
    (hcx : 1 / 2 ≤ specialDenom c x) (hcy : 1 / 2 ≤ specialDenom c y) :
    dist (specialMap c x) (specialMap c y) ≤ 8 * dist (specialMap b x) (specialMap b y) := by
  have hcx' : 0 < specialDenom c x := by linarith
  have hcy' : 0 < specialDenom c y := by linarith
  have h0 : 0 ≤ sqLength (x - y) := (sq_nonneg _).trans (dist_sq_le x y)
  have hl : (1 / 2 : ℝ) * (1 / 2) ≤ specialDenom c x * specialDenom c y := by gcongr
  have hu : specialDenom b x * specialDenom b y ≤ 2 * 2 := by gcongr
  have h := sq_le_dist (specialMap b x) (specialMap b y)
  rw [specialMap_distance_sq hbx hby, div_le_iff₀ (by positivity)] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  apply (dist_sq_le _ _).trans
  rw [specialMap_distance_sq hcx' hcy']
  refine (div_le_div_of_nonneg_left h0 (by norm_num) hl).trans ?_
  rw [div_le_iff₀ (by norm_num)]
  nlinarith only [h', sq_nonneg (dist (specialMap b x) (specialMap b y))]

/-- Uniform denominator bounds on the physical observation cube. -/
theorem time_denominator_bounds {r h : ℝ} (hr : 0 ≤ r) (hh : |h| * r ≤ 1 / 8)
    {x : Point 2} (hx : ‖x‖ ≤ r) :
    1 / 2 ≤ specialDenom (timeParameter h) x ∧ specialDenom (timeParameter h) x ≤ 2 := by
  have hs := sqLength_le_three (z := x) (L := r) fun i => (norm_le_pi_norm x i).trans hx
  have hb : sqLength (timeParameter h) = |h| ^ 2 :=
    (timeParameter_sq _).trans (sq_abs _).symm
  have hn : sqLength (-timeParameter h) = |h| ^ 2 := by
    simpa [sqLength, neg_dotProduct, dotProduct_neg] using hb
  refine ⟨specialDenom_lower (abs_nonneg h) hr hh hb hs, ?_⟩
  have hneg := specialDenom_lower (abs_nonneg h) hr hh hn hs
  have he : |h| ^ 2 * sqLength x ≤ 3 * (1 / 8 : ℝ) ^ 2 := by
    calc
      _ ≤ |h| ^ 2 * (3 * r ^ 2) := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
      _ = 3 * (|h| * r) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hr) hh _)
        (by norm_num)
  rw [specialDenom, hn, neg_dotProduct] at hneg
  rw [specialDenom, hb]
  linarith

/-- The two samplers may have different mesh lengths. -/
theorem sampling_distance {a b : ℝ} (P : Grid a) (Q : Grid b) (ha : 0 < a) (hb : 0 < b)
    {x y u v : Point 2} (h : dist u v ≤ 8 * dist x y) :
    b * (latticeRadius (Q.site u - Q.site v) : ℝ) ≤
      2 * b + 8 * (2 * a + a * (latticeRadius (P.site x - P.site y) : ℝ)) := by
  have hP (x : Point 2) : dist (latticePoint a (P.site x)) x ≤ a := by
    rw [dist_eq_norm]; exact P.close x
  have hQ (u : Point 2) : dist (latticePoint b (Q.site u)) u ≤ b := by
    rw [dist_eq_norm]; exact Q.close u
  have hs : dist x y ≤ 2 * a + a * (latticeRadius (P.site x - P.site y) : ℝ) := by
    rw [← site_distance ha]
    have ht := dist_triangle x (latticePoint a (P.site x)) y
    rw [dist_comm x (latticePoint a (P.site x))] at ht
    linarith only [ht, hP x, hP y,
      dist_triangle (latticePoint a (P.site x)) (latticePoint a (P.site y)) y]
  rw [← site_distance hb]
  have ht := dist_triangle (latticePoint b (Q.site u)) v (latticePoint b (Q.site v))
  rw [dist_comm v] at ht
  linarith only [ht, hQ u, hQ v, h, hs, dist_triangle (latticePoint b (Q.site u)) u v]

/-- Every image point within a quarter of the observation radius of a
transformed center has a controlled preimage. This gives coverage, not
only a bound for pairs of already active signal points. -/
theorem time_preimage {R h : ℝ} {x y : Point 2} (hR : 0 ≤ R) (hh : |h| * R ≤ 1 / 8)
    (hx : ‖x‖ ≤ R) (himage : ‖specialMap (timeParameter h) x‖ ≤ 3 * R)
    (hy : dist y (specialMap (timeParameter h) x) ≤ R / 4) :
    ∃ z, specialMap (timeParameter h) z = y ∧
      dist z x ≤ 8 * dist y (specialMap (timeParameter h) x) := by
  let b := timeParameter h
  let w := specialMap b x
  have hl : 1 / 2 ≤ specialDenom b x := (time_denominator_bounds hR hh hx).1
  have hu : specialDenom b x ≤ 2 := (time_denominator_bounds hR hh hx).2
  have hx' : 0 < specialDenom b x := lt_of_lt_of_le (by norm_num) hl
  have hw : 1 / 2 ≤ specialDenom (-b) w := by
    rw [show w = specialMap b x from rfl, specialDenom_neg_specialMap hx', ← one_div]
    exact one_div_le_one_div_of_le hx' hu
  have hwy : ‖y‖ ≤ 13 / 4 * R := by
    rw [dist_eq_norm] at hy
    linarith only [hy, himage, norm_le_norm_sub_add y (specialMap (timeParameter h) x)]
  have hy' : 1 / 8 ≤ specialDenom (-b) y := by
    have hd : |(-b) ⬝ᵥ y| ≤ 13 / 32 := by
      simp only [b, timeParameter, neg_dotProduct, smul_dotProduct, single_dotProduct,
        smul_eq_mul, one_mul, abs_neg, abs_mul]
      have hc : |y 0| ≤ 13 / 4 * R := (norm_le_pi_norm _ _).trans hwy
      linarith only [mul_le_mul_of_nonneg_left hc (abs_nonneg h), hh]
    have hs (v : Point 2) : 0 ≤ sqLength v := by rw [← radius_sq]; exact sq_nonneg _
    rw [specialDenom]
    linarith only [le_trans (le_abs_self _) hd, mul_nonneg (hs (-b)) (hs y)]
  have hpy : 0 < specialDenom (-b) y := lt_of_lt_of_le (by norm_num) hy'
  have hpw : 0 < specialDenom (-b) w := lt_of_lt_of_le (by norm_num) hw
  refine ⟨specialMap (-b) y, by simpa only [neg_neg] using specialMap_neg_specialMap hpy, ?_⟩
  have hprod : (1 / 8 : ℝ) * (1 / 2) ≤ specialDenom (-b) y * specialDenom (-b) w := by
    gcongr
  have h0 : 0 ≤ sqLength (y - w) := (sq_nonneg _).trans (dist_sq_le _ _)
  have he := specialMap_distance_sq hpy hpw
  rw [show specialMap (-b) w = x from specialMap_neg_specialMap hx'] at he
  apply le_of_sq_le_sq _ (by positivity)
  refine (dist_sq_le _ _).trans (he.trans_le ?_)
  refine (div_le_div_of_nonneg_left h0 (by norm_num) hprod).trans ?_
  rw [div_le_iff₀ (by norm_num)]
  change sqLength (y - w) ≤ (8 * dist y w) ^ 2 * _
  linarith only [sq_le_dist y w, sq_nonneg (dist y w)]

end UniqueCFT.Observation.Spin
end
