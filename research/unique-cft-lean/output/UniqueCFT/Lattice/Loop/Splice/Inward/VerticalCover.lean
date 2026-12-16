module

public import UniqueCFT.Lattice.Loop.Splice.Inward.VerticalRoom
public import UniqueCFT.Lattice.Loop.Splice.Edge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! A bounded room with straight and circular sides. The two
inclines at each pole have fixed slope independently of the scale. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical

open Set Metric Curve Narrow Bornology

variable (p : Track) {q : ℝ} {z : ℂ}

theorem core_bound (hs : q ≤ p.ρ/1024) (hz : z ∈ core p q) : ‖z‖ ≤ 800*p.ρ := by
  have hy : |z.im+p.ρ/2| < 710*p.ρ :=
    hz.2.trans_le (max_le (by linarith only [hs,p.size]) (by linarith only [hs,hz.1,p.size]))
  apply (Complex.norm_le_abs_re_add_abs_im z).trans
  rcases le_total 0 z.im with h|h
  · rw [abs_of_nonneg h]
    linarith only [hs,p.size,hz.1,(abs_lt.mp hy).2]
  rw [abs_of_nonpos h]
  linarith only [hs,p.size,hz.1,(abs_lt.mp hy).1]

theorem room_bound (_hq : 0 < q) (hs : q ≤ p.ρ/1024) (hz : z ∈ room p q) :
    ‖z‖ ≤ 800*p.ρ := by
  have hh (j : Bool) (hj : z ∈ pad p q j) : ‖z‖ ≤ 800*p.ρ := by
    obtain ⟨hx,ht,hu⟩ := pad_strip hj
    have hi : |z.im| ≤ 2*p.ρ := by
      cases j <;> simp only [rise, Bool.false_eq_true, ↓reduceIte] at ht hu <;>
        apply abs_le.mpr <;> constructor <;> linarith only [p.size,hs,ht,hu]
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith only [p.size,hs,hx,hi])
  exact hz.elim (core_bound p hs) (fun h => h.elim (hh false) (hh true))

theorem room_bounded (hq : 0 < q) (hs : q ≤ p.ρ/1024) : IsBounded (room p q) :=
  isBounded_iff_forall_norm_le.mpr ⟨800*p.ρ,fun _ hz => room_bound p hq hs hz⟩

private theorem slope_cover (m b R : ℝ) :
    CurveCover {z : ℂ | z.im = m*z.re+b ∧ ‖z‖ ≤ R} := by
  let f (x : ℝ) : ℂ := x+((m*x+b : ℝ):ℂ)*Complex.I
  have hc : ContDiff ℝ 1 f := by
    have hg : ContDiff ℝ 1 (fun x : ℝ => m*x+b) := by fun_prop
    exact Complex.ofRealCLM.contDiff.add
      ((Complex.ofRealCLM.contDiff.comp hg).mul contDiff_const)
  apply (CurveCover.smooth (neg_le_self (abs_nonneg R)) hc.contDiffOn).mono
  rintro z ⟨hz,hn⟩
  have hi := (Complex.abs_re_le_norm z).trans (hn.trans (le_abs_self R))
  exact ⟨z.re,abs_le.mp hi,by unfold f; rw [← hz,Complex.re_add_im]⟩

private theorem wall (d : ℝ) : Edge {z : ℂ | |z.re| < d} := by
  apply Edge.lt Complex.continuous_re.abs continuous_const
  intro R
  refine ((level_re d R).union (level_re (-d) R)).mono ?_
  rintro z ⟨he,hm⟩
  rcases le_total 0 z.re with h|h
  · exact Or.inl ⟨(abs_of_nonneg h).symm.trans he,hm⟩
  rw [abs_of_nonpos h] at he
  exact Or.inr ⟨by linarith only [he],hm⟩

private theorem roof (c d e : ℝ) :
    Edge {z : ℂ | |z.im+c| < max d (e+64*|z.re|)} := by
  apply Edge.lt (Complex.continuous_im.add continuous_const).abs
    (continuous_const.max (continuous_const.add (continuous_const.mul Complex.continuous_re.abs)))
  intro R
  refine (((level_im (d-c) R).union (level_im (-d-c) R)).union
    (((slope_cover 64 (e-c) R).union (slope_cover (-64) (e-c) R)).union
      ((slope_cover (-64) (-e-c) R).union (slope_cover 64 (-e-c) R)))).mono ?_
  rintro z ⟨he,hm⟩
  change |z.im+c| = max d (e+64*|z.re|) at he
  rcases max_choice d (e+64*|z.re|) with h|h
  · rw [h] at he
    rcases le_total 0 (z.im+c) with hv|hv
    · rw [abs_of_nonneg hv] at he
      exact Or.inl (Or.inl ⟨by linarith only [he],hm⟩)
    rw [abs_of_nonpos hv] at he
    exact Or.inl (Or.inr ⟨by linarith only [he],hm⟩)
  rw [h] at he
  refine Or.inr ?_
  rcases le_total 0 (z.im+c) with hv|hv
  · rw [abs_of_nonneg hv] at he
    rcases le_total 0 z.re with hw|hw
    · rw [abs_of_nonneg hw] at he
      exact Or.inl (Or.inl ⟨by linarith only [he],hm⟩)
    rw [abs_of_nonpos hw] at he
    exact Or.inl (Or.inr ⟨by linarith only [he],hm⟩)
  rw [abs_of_nonpos hv] at he
  rcases le_total 0 z.re with hw|hw
  · rw [abs_of_nonneg hw] at he
    exact Or.inr (Or.inl ⟨by linarith only [he],hm⟩)
  rw [abs_of_nonpos hw] at he
  exact Or.inr (Or.inr ⟨by linarith only [he],hm⟩)

theorem core_cover (hq : 0 < q) (hs : q ≤ p.ρ/1024) :
    CurveCover (frontier (core p q)) :=
  ((wall (10*p.ρ+q)).inter (roof (p.ρ/2) (p.ρ/2+q) (p.ρ/4+q/2))).cover
    ((room_bounded p hq hs).subset subset_union_left)

theorem rim_cover (q : ℝ) : CurveCover (rim p q) :=
  (CurveCover.sphere _ _).union (CurveCover.sphere _ _)

theorem room_cover (hq : 0 < q) (hs : q ≤ p.ρ/1024) :
    CurveCover (frontier (room p q)) := by
  have hp (j : Bool) : CurveCover (frontier (pad p q j)) :=
    (CurveCover.sphere _ _).mono frontier_ball_subset_sphere
  exact ArcLoop.Reverse.cover_union (core_cover p hq hs)
    (ArcLoop.Reverse.cover_union (hp false) (hp true))

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical
end
