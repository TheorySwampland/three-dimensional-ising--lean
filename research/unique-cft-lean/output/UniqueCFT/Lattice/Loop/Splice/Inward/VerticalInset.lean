module

public import UniqueCFT.Lattice.Loop.Splice.Inward.VerticalGrowth
public import UniqueCFT.Lattice.Loop.Splice.Inward.VerticalRoom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The flared room contracts about the fixed midpoint. As a tangent
pad moves inward, its part below the old pad center enters the core.
A smaller core alone separates all three observation windows. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical

open Anchor Set Metric Curve Filter
open scoped Topology

variable {p : Track} {q k : ℝ} {z : ℂ} {j : Bool}

theorem weak_core (hz : z ∈ closure (core p q)) :
    |z.re| ≤ 10*p.ρ+q ∧ |z.im+p.ρ/2| ≤ max (p.ρ/2+q) (p.ρ/4+q/2+64*|z.re|) := by
  have hc : IsClosed {w : ℂ | |w.re| ≤ 10*p.ρ+q ∧
      |w.im+p.ρ/2| ≤ max (p.ρ/2+q) (p.ρ/4+q/2+64*|w.re|)} :=
    (isClosed_le Complex.continuous_re.abs continuous_const).inter
      (isClosed_le (Complex.continuous_im.add continuous_const).abs
        (continuous_const.max (continuous_const.add
          (continuous_const.mul Complex.continuous_re.abs))))
  apply closure_minimal _ hc hz
  exact fun _ h => ⟨h.1.le,h.2.le⟩

theorem core_shrink (hq : 0 < q) (hk : k ∈ Ioo 0 1) (hz : z ∈ closure (core p q)) :
    dilation p k z ∈ core p q := by
  obtain ⟨hx,hy⟩ := weak_core hz
  have hi := mul_lt_mul_of_pos_right hk.2 p.size
  have hu := mul_lt_mul_of_pos_right hk.2 hq
  rw [core,mem_ofPred_eq,dilation_re,dilation_im,abs_mul,abs_mul,abs_of_pos hk.1]
  refine ⟨by linarith only [mul_le_mul_of_nonneg_left hx hk.1.le,hi,hu],?_⟩
  rcases le_max_iff.mp hy with hy|hy
  · exact lt_max_of_lt_left (by linarith only [mul_le_mul_of_nonneg_left hy hk.1.le,hi,hu])
  exact lt_max_of_lt_right (by linarith only [mul_le_mul_of_nonneg_left hy hk.1.le,hi,hu])

theorem pad_shrink (hq : 0 < q) (hk : k ∈ Ioo 0 1) (hz : z ∈ closure (pad p q j)) :
    dilation p k z ∈ room p q := by
  have hd := mem_closedBall.mp (closure_ball_subset_closedBall hz)
  have he := (Complex.abs_re_le_norm (z - center p q j)).trans (by rwa [← dist_eq_norm] : ‖z - center p q j‖ ≤ q)
  rw [Complex.sub_re,center_re,sub_zero] at he
  have hx : |(dilation p k z).re| < 10*p.ρ+q := by
    rw [dilation_re,abs_mul,abs_of_pos hk.1]
    exact ((mul_le_of_le_one_left (abs_nonneg _) hk.2.le).trans he).trans_lt
      (lt_add_of_pos_left _ (by linarith only [p.size]))
  by_cases hy : |(dilation p k z).im+p.ρ/2| < p.ρ/2+q
  · exact Or.inl ⟨hx,lt_max_of_lt_left hy⟩
  have ht : dist (dilation p k z) (dilation p k (center p q j)) < q := by
    rw [dilation,dilation,dist_add_right,dist_smul₀,Real.norm_of_nonneg hk.1.le,dist_sub_right]
    exact (mul_le_mul_of_nonneg_left hd hk.1.le).trans_lt (mul_lt_of_lt_one_left hq hk.2)
  have hs (b : Bool) (hb : |(dilation p k z).im-(center p q b).im| ≤
      |(dilation p k z).im-(dilation p k (center p q j)).im|) :
      dilation p k z ∈ pad p q b := by
    apply mem_ball.mpr
    refine lt_of_le_of_lt ?_ ht
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg,dist_eq_norm,dist_eq_norm,Complex.sq_norm,
      Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,Complex.sub_re,
      Complex.sub_re,Complex.sub_im,Complex.sub_im,dilation_re p k (center p q j),
      center_re,center_re,mul_zero]
    apply add_le_add le_rfl
    simpa only [sq] using sq_le_sq.mpr hb
  have hh := dilation_im p k (center p q j)
  have hl : |(dilation p k (center p q j)).im+p.ρ/2| ≤ p.ρ/2+q := by
    rw [hh,abs_mul,abs_of_pos hk.1]
    refine (mul_le_of_le_one_left (abs_nonneg _) hk.2.le).trans ?_
    cases j <;> simp only [center,Bool.false_eq_true,↓reduceIte,abs_le] <;>
      constructor <;> linarith only [hq,p.size]
  right
  rcases le_or_gt 0 ((dilation p k z).im+p.ρ/2) with ha | ha
  · left
    rw [abs_of_nonneg ha] at hy
    apply hs
    rw [show (center p q false).im = q by rfl,abs_of_nonneg (by linarith only [hy])]
    exact le_trans (by linarith only [(abs_le.mp hl).2]) (le_abs_self _)
  right
  rw [abs_of_neg ha] at hy
  apply hs
  rw [show (center p q true).im = -p.ρ-q by rfl,abs_of_nonpos (by linarith only [hy])]
  exact le_trans (by linarith only [(abs_le.mp hl).1]) (neg_le_abs _)

theorem core_inset (p : Track) (hq : 0 < q) : Inset (core p q) p.midpoint := by
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with k hk z hz
  rw [show k • z - (k-1) • p.midpoint = dilation p k z by
    rw [dilation,sub_smul,one_smul,smul_sub]; abel]
  exact core_shrink hq hk hz

theorem room_inset (p : Track) (hq : 0 < q) : Inset (room p q) p.midpoint := by
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with k hk z hz
  rw [show k • z - (k-1) • p.midpoint = dilation p k z by
    rw [dilation,sub_smul,one_smul,smul_sub]; abel]
  rw [room,joint,closure_union,closure_union] at hz
  rcases hz with hz|hz|hz
  · exact Or.inl (core_shrink hq hk hz)
  · exact pad_shrink hq hk hz
  exact pad_shrink hq hk hz

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track.Vertical
end
