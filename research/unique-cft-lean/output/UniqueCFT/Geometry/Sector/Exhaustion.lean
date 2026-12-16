module

public import UniqueCFT.Geometry.Sector.Bounds
public import UniqueCFT.Geometry.Sector.Trim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exhaustion by changes away from the center and infinity

At the center there is strict slack in the inverse depth. At infinity the
strict height inequality makes the coefficient of the point's parabola
larger than the common roof coefficient. Both inequalities hold on one
neighborhood of the point.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Wedge RayCut Set Filter Topology

variable {F : Profile} {c t z y : ℝ} {p : Point}

private theorem roof_near (ht : 0 < t) (hw : 0 < height 0 p)
    (hy : |y-z| < Real.sqrt (((depth 0 p)⁻¹-c)/t)) :
    parabola t z c y ≤ price p y := by
  rw [Real.lt_sqrt (abs_nonneg _),sq_abs,lt_div_iff₀ ht] at hy
  exact (show c+t*(y-z)^2 ≤ (depth 0 p)⁻¹ by linarith only [hy]).trans
    (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hw.le))

private theorem roof_far (ht : 0 < t) (hw : 0 < height 0 p) (he : c < (depth 0 p)⁻¹)
    (hy : |p.2.1/depth 0 p-z| < (1-Real.sqrt (t*height 0 p))*|y-z|) :
    parabola t z c y ≤ price p y := by
  have hn : Real.sqrt (t*height 0 p)*|y-z| ≤ |y-p.2.1/depth 0 p| := by
    linarith only [hy, abs_sub_le y (p.2.1/depth 0 p) z]
  have hu := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hn 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg ht.le hw.le), sq_abs, sq_abs] at hu
  apply add_le_add he.le
  rw [le_div_iff₀ hw]
  linarith only [hu]

theorem Fits.exists_trim (h : Fits c t z F) (ht : 0 < t) (hp : p ∈ sector F t⁻¹) :
    ∃ n : ℕ, p ∈ sector (trim c t z n F) t⁻¹ := by
  let m (q : Point) := Real.sqrt (((depth 0 q)⁻¹-c)/t)
  let k (q : Point) := 1-Real.sqrt (t*height 0 q)
  let u (q : Point) := |q.2.1/depth 0 q-z|
  have hd := cone_depth hp.1
  have he := h.depth_lt hp.1
  have hm : 0 < m p := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr he) ht)
  have hk : 0 < k p := by
    apply sub_pos.mpr
    rw [Real.sqrt_lt' one_pos, one_pow, mul_comm, ← lt_div_iff₀ ht, one_div]
    exact hp.2
  obtain ⟨n,hn⟩ := exists_nat_gt (max (2 / m p) (u p / k p+1))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn
  have h₃ : 2 < ((n:ℝ)+1) * m p := by linarith only [hm, (div_lt_iff₀ hm).mp h₁]
  have h₄ : u p < k p*((n:ℝ)-1) := by
    rw [mul_comm, ← div_lt_iff₀ hk]
    linarith only [h₂]
  have hm' : ContinuousAt m p :=
    (((depth_continuous.continuousAt.inv₀ hd.ne').sub_const c).div_const t).sqrt
  have hk' : ContinuousAt k p :=
    continuousAt_const.sub (continuousAt_const.mul (height_continuous hd)).sqrt
  have hu' : ContinuousAt u p := ((angle_continuous hd).sub_const z).abs
  have hm₁ : ∀ᶠ q in 𝓝 p, 2 < ((n:ℝ)+1) * m q :=
    (hm'.const_mul _).eventually (lt_mem_nhds h₃)
  have hk₁ : ∀ᶠ q in 𝓝 p, 0 < k q := hk'.eventually (lt_mem_nhds hk)
  have hu₁ : ∀ᶠ q in 𝓝 p, u q < k q*((n:ℝ)-1) := hu'.eventually_lt (hk'.mul_const _) h₄
  refine ⟨n, ?_, hp.2⟩
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(isOpen_cone F).mem_nhds hp.1,hm₁,hk₁,hu₁] with q hq hm₂ hk₂ hu₂
  have hw := cone_height hq
  refine ⟨cone_depth hq,hw,fun y => ?_⟩
  by_cases hnear : 2 ≤ ((n:ℝ)+1)*|y-z|
  · by_cases hfar : |y-z| ≤ (n:ℝ)-1
    · rw [trim_eq n hnear hfar]
      exact cone_le hq y
    · exact ((h.trimmed n).upper y).trans (roof_far ht hw (h.depth_lt hq)
        (hu₂.trans (mul_lt_mul_of_pos_left (lt_of_not_ge hfar) hk₂)))
  · exact ((h.trimmed n).upper y).trans (roof_near ht hw
      (lt_of_mul_lt_mul_left ((lt_of_not_ge hnear).trans hm₂) (by positivity)))

theorem Fits.exhaust (h : Fits c t z F) (ht : 0 < t) :
    sector F t⁻¹ = ⋃ n : ℕ, sector (trim c t z n F) t⁻¹ := by
  ext p
  rw [mem_iUnion]
  exact ⟨h.exists_trim ht, fun ⟨n,hn⟩ => sector_anti (h.trim_le n) _ hn⟩

end UniqueCFT.Geometry.Sector
end
