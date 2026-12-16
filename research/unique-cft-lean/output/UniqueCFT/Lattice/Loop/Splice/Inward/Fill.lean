module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Contract
import Mathlib.Tactic.Linarith

/-! Fill the seams above the supporting disk. The short outward
region is defined by two strict circle inequalities. Its closure
contracts into their intersection or into the lower disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Set Metric Filter Anchor Curve Geometry.Collar.Chart Narrow
open scoped Topology

variable (p : Track) {z : ℂ} {k : ℝ}

def cap := {z : ℂ | 2*p.r*z.im < (curvature-1)*radial z ∧ radial z < p.b*p.r*z.re}
def body := disk p.r ∪ apron p.s p.d
def filled := p.body ∪ p.cap

theorem cap_open : IsOpen p.cap :=
  (isOpen_lt (continuous_const.mul Complex.continuous_im)
    (continuous_const.mul radial_continuous)).inter
    (isOpen_lt radial_continuous (continuous_const.mul Complex.continuous_re))

theorem cap_bound : p.cap ⊆ ball 0 (p.b*p.r) := by
  intro z hz
  have hu := hz.2.trans_le (mul_le_mul_of_nonneg_left (Complex.re_le_norm z) p.length.le)
  rw [radial_norm,sq] at hu
  exact mem_ball_zero_iff.mpr (lt_of_mul_lt_mul_right hu (norm_nonneg _))

theorem stream_cap : stream p.r p.b ⊆ p.cap := by
  intro z hz
  have hh := hz.2.1
  have hu := hz.2.2
  rw [shifted_height,shifted_gap] at hh
  rw [shifted_gap,Complex.sub_re,show (pole p.r).re = 0 from rfl,sub_zero] at hu
  constructor <;> rw [radial] <;> linarith only [hh,hu]

theorem cap_stream (hz : z ∈ p.cap) (hr : p.r < dist z (pole p.r)) :
    z ∈ stream p.r p.b := by
  obtain ⟨hh,hu⟩ := hz
  rw [radial] at hh hu
  refine ⟨above p.rad hr,?_,?_⟩
  · rw [shifted_height,shifted_gap]
    linarith only [hh]
  rw [shifted_gap,Complex.sub_re,show (pole p.r).re = 0 from rfl,sub_zero]
  linarith only [hu]

theorem shrink_cap (hk : 0 < k) (hu : k < 1) (hw : p.shrink k z ∉ disk p.r)
    (hz : z ∈ closure p.cap) : p.shrink k z ∈ p.cap := by
  have h₁ : ‖z‖ ≤ p.b*p.r := by
    have hh := closure_ball_subset_closedBall ((closure_mono p.cap_bound) hz)
    rwa [mem_closedBall,dist_zero_right] at hh
  have h₂ : 2*p.r*z.im ≤ (curvature-1)*radial z :=
    closure_minimal (s := p.cap) (fun _ hx => hx.1.le) (isClosed_le (continuous_const.mul Complex.continuous_im)
      (continuous_const.mul radial_continuous)) hz
  have h₃ : radial z ≤ p.b*p.r*z.re :=
    closure_minimal (s := p.cap) (fun _ hx => hx.2.le) (isClosed_le radial_continuous
      (continuous_const.mul Complex.continuous_re)) hz
  have hy : (p.r+(curvature-1)*p.r)*z.im < p.r*p.r := by
    have hx := (Complex.im_le_norm z).trans h₁
    have hb : curvature*z.im < p.r := by
      linarith only [mul_le_mul_of_nonneg_left hx curvature_pos.le,
        mul_le_mul_of_nonneg_right p.narrow p.rad.le,p.rad]
    linarith only [mul_lt_mul_of_pos_right hb p.rad]
  refine ⟨p.shrink_above hk hu p.rad (by unfold curvature; norm_num) h₂ hy,?_⟩
  rw [p.shrink_real]
  exact (p.radial_shrink hk hu hw).trans_le
    ((mul_le_mul_of_nonneg_left h₃ hk.le).trans_eq (mul_left_comm _ _ _))

theorem body_open : IsOpen p.body := isOpen_ball.union (apron_open _ _)
theorem body_bound : Bornology.IsBounded p.body :=
  isBounded_ball.union (isBounded_ball.subset sdiff_subset)
theorem body_point : pole p.r ∈ p.body := Or.inl (mem_ball_self p.rad)

theorem body_inset : Inset p.body (pole p.r) := by
  filter_upwards [show ∀ᶠ k : ℝ in 𝓝[<] 1, k < 1 from self_mem_nhdsWithin,
    (eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds,
    Inset.disk (c := pole p.r) p.rad] with k hk hp hd z hz
  rw [body,closure_union] at hz
  rcases hz with hz|hz
  · exact Or.inl (hd z hz)
  exact or_iff_not_imp_left.mpr (fun hw => p.shrink_apron hp hk hw hz)

theorem filled_inset : Inset p.filled (pole p.r) := by
  filter_upwards [show ∀ᶠ k : ℝ in 𝓝[<] 1, k < 1 from self_mem_nhdsWithin,
    (eventually_gt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds,
    p.body_inset] with k hk hp hd z hz
  rw [filled,closure_union] at hz
  rcases hz with hz|hz
  · exact Or.inl (hd z hz)
  exact or_iff_not_imp_left.mpr (fun hw => p.shrink_cap hp hk (fun h => hw (.inl h)) hz)

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
