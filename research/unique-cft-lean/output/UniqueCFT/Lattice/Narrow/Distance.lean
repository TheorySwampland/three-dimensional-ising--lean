module

public import UniqueCFT.Lattice.Narrow.DistanceCone
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

/-! Every bounded portion of a positive distance level in the plane
has a rectifiable cover. No regularity of the original set and no
generic choice of radius is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow.CurveCover

open Set Metric

variable {A U : Set ℂ} {t : ℝ}

private theorem distance_small (hb : Bornology.IsBounded A) (ht : 0 < t)
    (hd : ∀ z ∈ A, infDist z U = t) (ha : ∀ z ∈ A, ∀ w ∈ A, dist w z ≤ t/2) :
    CurveCover A := by
  let g := fun z : ℂ => Complex.I*z
  have hg : Isometry g := Isometry.of_dist_eq fun z w => by
    simp only [g,dist_eq_norm,←mul_sub,norm_mul,Complex.norm_I,one_mul]
  have hf : Isometry (fun z : ℂ => -g z) := Isometry.of_dist_eq fun z w => by
    rw [dist_neg_neg,hg.dist_eq]
  have hn : Isometry (fun z : ℂ => -z) := Isometry.of_dist_eq dist_neg_neg
  have hc : ∀ {f : ℂ → ℂ}, Isometry f → CurveCover (face U A t f) := face_cover hb ht hd ha
  apply (((hc isometry_id).union (hc hn)).union ((hc hg).union (hc hf))).mono
  intro z hz
  have hu : U.Nonempty := by
    by_contra he
    have hh := hd z hz
    rw [not_nonempty_iff_eq_empty.mp he,infDist_empty] at hh
    exact ht.ne hh
  obtain ⟨p,hp,he⟩ := exists_mem_closure_infDist_eq_dist hu z
  have hu := he.symm.trans (hd z hz)
  have hw : t ≤ |p.re - z.re| + |p.im - z.im| := by
    rw [← hu,dist_comm,dist_eq_norm,←Complex.sub_re,←Complex.sub_im]
    exact Complex.norm_le_abs_re_add_abs_im _
  by_cases hy : t/2 ≤ p.im-z.im
  · exact .inl (.inl ⟨hz,p,hp,hu,hy⟩)
  by_cases hy' : t/2 ≤ z.im-p.im
  · exact .inl (.inr ⟨hz,p,hp,hu,by simp only [Complex.neg_im,neg_sub_neg,hy']⟩)
  have hi : |p.im-z.im| ≤ t/2 := abs_le.mpr
    ⟨by linarith only [hy'],le_of_not_ge hy⟩
  have hh : t/2 ≤ |p.re-z.re| := by linarith only [hi,hw]
  rcases le_total z.re p.re with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hh
    exact .inr (.inl ⟨hz,p,hp,hu,by simpa [g] using hh⟩)
  rw [abs_of_nonpos (sub_nonpos.mpr h)] at hh
  exact .inr (.inr ⟨hz,p,hp,hu,by simp [g]; linarith only [hh]⟩)

theorem distance (hb : Bornology.IsBounded A) (ht : 0 < t)
    (hd : ∀ z ∈ A, infDist z U = t) : CurveCover A := by
  obtain ⟨s,_,hs,hc⟩ := exists_finite_cover_balls_of_isCompact_closure hb.isCompact_closure
    (show 0 < t/4 by linarith only [ht])
  apply (biUnion hs.toFinset (f := fun c => A ∩ ball c (t/4)) ?_).mono
  · intro z hz
    obtain ⟨c,hc',hz'⟩ := mem_iUnion₂.mp (hc hz)
    exact mem_iUnion₂.mpr ⟨c,hs.mem_toFinset.mpr hc',hz,hz'⟩
  intro c _
  apply distance_small (hb.subset inter_subset_left) ht (fun z hz => hd z hz.1)
  rintro z ⟨_,hz⟩ w ⟨_,hw⟩
  rw [mem_ball] at hz hw
  linarith only [dist_triangle_right w z c,hz,hw]

end UniqueCFT.Narrow.CurveCover
end
