module

public import UniqueCFT.Entropy.Inner.Radial.Pieces
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! For a point of the removed layer, follow a violated support
inequality backwards to the first contact on its arc. The endpoint
directions have zero speed. Differentiation in the interior normal
angle identifies the contact point without a regularity assumption
on the entropy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open Set Real Metric Geometry Geometry.Polygon Filter
open scoped Topology

variable {n : ℕ} {q s t r θ : ℝ} {z : ℂ}

private theorem contact_point (hθ : θ ∈ Ioo 0 (turn n))
    (he : support θ z = r)
    (hu : ∀ φ ∈ Icc 0 (turn n), support φ z ≤ r) :
    z = asComplex (r • normal θ) := by
  have hm : IsLocalMax (fun φ => support φ z) θ := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with φ hφ
    exact (hu φ (Ioo_subset_Icc_self hφ)).trans_eq he.symm
  have hd : HasDerivAt (fun φ => support φ z)
      (cos θ * z.re + -sin θ * z.im) θ :=
    ((hasDerivAt_sin θ).mul_const z.re).add ((hasDerivAt_cos θ).mul_const z.im)
  have ht := hm.hasDerivAt_eq_zero hd
  rw [support_apply] at he
  apply Complex.ext <;>
    simp only [asComplex, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, normal]
  · linarith only [congrArg (fun a => sin θ * a) he, congrArg (fun a => cos θ * a) ht,
      congrArg (fun a => a * z.re) (sin_sq_add_cos_sq θ)]
  · linarith only [congrArg (fun a => cos θ * a) he, congrArg (fun a => sin θ * a) ht,
      congrArg (fun a => a * z.im) (sin_sq_add_cos_sq θ)]

theorem radial_first_contact (hn : 2 ≤ n) (hst : s ≤ t)
    (hs : ∀ φ ∈ Icc 0 (turn n), support φ z < radialSupport n q s φ)
    (ht : ∃ φ ∈ Icc 0 (turn n), radialSupport n q t φ ≤ support φ z) :
    z ∈ radialChart n q '' (Ioc s t ×ˢ Ioo 0 (turn n)) := by
  let E := (Icc s t ×ˢ Icc 0 (turn n)) ∩
    {p : ℝ × ℝ | radialSupport n q p.1 p.2 ≤ support p.2 z}
  have hc : IsCompact E := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le ?_ ?_)
    · simp only [radialSupport, support_apply, radialVertex]; fun_prop
    · simp only [support_apply]; fun_prop
  obtain ⟨φ,hφ,hφ'⟩ := ht
  obtain ⟨⟨r,θ⟩,⟨⟨⟨hr,hr'⟩,hθ⟩,hl⟩,hm⟩ := hc.exists_isMinOn
    ⟨(t,φ),⟨⟨hst,le_rfl⟩,hφ⟩,hφ'⟩ continuous_fst.continuousOn
  change s ≤ r at hr
  change r ≤ t at hr'
  change θ ∈ Icc 0 (turn n) at hθ
  change radialSupport n q r θ ≤ support θ z at hl
  have hp : s < r := lt_of_le_of_ne hr (fun he => (hs θ hθ).not_ge (he.symm ▸ hl))
  have hi := radialSupport_interior hn hθ (hl.trans_lt (hs θ hθ))
  have hu (a : ℝ) (ha : a ∈ Icc 0 (turn n)) : support a z ≤ radialSupport n q r a := by
    have ht' : Continuous (fun u : ℝ => radialSupport n q u a) := by
      simp only [radialSupport, support_apply, radialVertex]; fun_prop
    apply ge_of_tendsto (ht'.continuousWithinAt (s := Iio r) (x := r)).tendsto
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds hp)] with u (hur : u < r) (hsu : s < u)
    apply le_of_not_gt
    intro hh
    have hE : (u,a) ∈ E := ⟨⟨⟨hsu.le,hur.le.trans hr'⟩,ha⟩,hh.le⟩
    exact hur.not_ge (hm hE)
  have he := le_antisymm (hu θ hθ) hl
  have hw : z - radialVertex n q r = asComplex (r • normal θ) := by
    apply contact_point (n := n) hi
    · rw [map_sub,he,radialSupport,add_sub_cancel_left]
    · intro a ha
      rw [map_sub,sub_le_iff_le_add']
      exact hu a ha
  refine ⟨(r,θ),⟨⟨hp,hr'⟩,hi⟩,?_⟩
  rw [radialChart_eq, ← hw, add_sub_cancel]

theorem radialPiece_cover (hn : 2 ≤ n) (hs : 0 < s) (ht : s ≤ t) (hq : t ≤ q) :
    centered n q s \ centered n q t = ⋃ k, radialPiece n q s t k := by
  refine Subset.antisymm ?_ (iUnion_subset (radialPiece_subset hn hs hq))
  rintro z ⟨hz,hzt⟩
  rw [centered_iff_support hn (hs.trans_le ht) hq] at hzt
  push Not at hzt
  obtain ⟨k,φ,hφ,hφ'⟩ := hzt
  let w := (↑((cycle n ^ k.val)⁻¹) : ℂ) * z
  have hm (a : ℝ) (ha : a ∈ Icc 0 (turn n)) : support a w < radialSupport n q s a := by
    rw [show support a w = _ from support_reverse _ _ _ _]
    exact centered_support hn ha hz k.val
  have hu : radialSupport n q t φ ≤ support φ w := by
    rw [show support φ w = _ from support_reverse _ _ _ _]
    exact hφ'
  refine mem_iUnion.mpr ⟨k,w,radial_first_contact hn ht hm ⟨φ,hφ,hu⟩,?_⟩
  unfold w
  rw [rotation_apply, ← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
