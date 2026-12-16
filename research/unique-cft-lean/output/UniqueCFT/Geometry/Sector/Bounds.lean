module

public import UniqueCFT.Geometry.Sector.Corners
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Interior and exterior witnesses for a quadratic angular band -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Wedge RayCut Set Filter Topology

variable {F : Profile} {c t z : ℝ} {p : Point}

theorem depth_continuous : Continuous (depth 0) := continuous_const.sub continuous_fst

theorem angle_continuous (hs : 0 < depth 0 p) :
    ContinuousAt (fun q => q.2.1 / depth 0 q) p :=
  (continuous_fst.comp continuous_snd).continuousAt.div depth_continuous.continuousAt hs.ne'

theorem Fits.depth_lt (h : Fits c t z F) (hp : p ∈ cone F) : c < (depth 0 p)⁻¹ := by
  let q (d : ℝ) : Point := (p.1-d,p.2.1,p.2.2)
  have hq : Tendsto q (𝓝[>] 0) (𝓝 p) := by
    have he : q 0 = p := by simp [q]
    have hc : Continuous q := by unfold q; fun_prop
    exact he ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨d,hd,hp'⟩ := (he.and (hq.eventually ((isOpen_cone F).eventually_mem hp))).exists
  have hm := (h.lower _).trans (cone_le hp' ((q d).2.1 / depth 0 (q d)))
  simp only [price, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero] at hm
  have he : depth 0 p < depth 0 (q d) := by unfold depth q; dsimp only; linarith
  exact hm.trans_lt ((inv_lt_inv₀ (cone_depth hp') (cone_depth hp)).mpr he)

theorem Fits.depth_bound (h : Fits c t z F) (hc : 0 < c) (hp : p ∈ cone F) :
    depth 0 p < c⁻¹ := by
  rw [← one_div, lt_div_iff₀ hc, mul_comm]
  have hv := h.depth_lt hp
  rw [← one_div, lt_div_iff₀ (cone_depth hp)] at hv
  exact hv

theorem Fits.mem_of_margin (h : Fits c t z F) (ht : 0 < t)
    (hs : 0 < depth 0 p) (hw : 0 < height 0 p)
    (he : c + 2*t*(p.2.1 / depth 0 p-z)^2 < (depth 0 p)⁻¹)
    (hb : 2*t < (height 0 p)⁻¹) : p ∈ cone F := by
  have hd := depth_continuous.continuousAt (x := p)
  have hh := height_continuous hs
  have hm := (continuousAt_const.add (continuousAt_const.mul
    (((angle_continuous hs).sub_const z).pow 2))).eventually_lt (hd.inv₀ hs.ne') he
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hd.eventually (lt_mem_nhds hs), hh.eventually (lt_mem_nhds hw), hm,
    (hh.inv₀ hw.ne').eventually (lt_mem_nhds hb)] with q _hs _hw hl hr
  refine ⟨_hs,_hw,fun y => (h.upper y).trans ?_⟩
  unfold price parabola
  rw [div_eq_mul_inv _ (height 0 q)]
  have hu := mul_le_mul_of_nonneg_left (le_of_lt hr) (sq_nonneg (y-q.2.1/depth 0 q))
  have hv := mul_nonneg ht.le (sq_nonneg (y-2*(q.2.1/depth 0 q)+z))
  simp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply] at hl hu
  linarith only [hl,hu,hv]

theorem Fits.nonempty (h : Fits c t z F) (hc : 0 < c) (ht : 0 < t) :
    (sector F t⁻¹).Nonempty := by
  let a := c + 2*t*z^2 + 1
  have ha : 0 < a := by unfold a; positivity
  let p : Point := (-a⁻¹,0,(2*t+1)⁻¹)
  have hd : depth 0 p = a⁻¹ := by simp [depth,p]
  have hv : height 0 p = (2*t+1)⁻¹ := by simp [height,p]
  have hs : 0 < depth 0 p := hd.symm ▸ inv_pos.mpr ha
  have hw : 0 < height 0 p := hv.symm ▸ inv_pos.mpr (by positivity)
  refine ⟨p,h.mem_of_margin ht hs hw ?_ ?_,?_⟩
  · rw [hd,inv_inv]
    simp [p,a]
  · rw [hv,inv_inv]; linarith
  · change height 0 p < t⁻¹
    rw [hv]
    exact inv_lt_inv₀ (by positivity) ht |>.mpr (by linarith)

end UniqueCFT.Geometry.Sector
end
