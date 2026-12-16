module

public import UniqueCFT.Lattice.Signed.Density

/-!
# The all-positive pivot controls every odd entry

The extreme ordered minor bounds both orientations of a pattern pair.
A fixed two-sided density bound then removes the normalization of
the two sign choices. No lower bound on an individual pattern is lost.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open Entropy MeasureTheory IsingI.BoxHit
open ConstructiveQFT.Model.Ising3D.ScalingLimit

private theorem bias_extreme {a b c d u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hn : 0 ≤ a+b) (ha : a ≤ 2*u) (hb : b ≤ 2*u) (hc : v/2 ≤ c) (hd : v/2 ≤ d)
    (hp : a*d ≤ c*b) (hq : b*d ≤ c*a) :
    |(a-b)/(2*u)| ≤ 4 * |(c-d)/(2*v)| := by
  have he : |a-b| * v ≤ 4*u * |c-d| := by
    calc
      _ ≤ |a-b| * (c+d) := mul_le_mul_of_nonneg_left (by linarith only [hc,hd]) (abs_nonneg _)
      _ ≤ (a+b) * (c-d) := by
        rcases le_total a b with h|h
        · rw [abs_of_nonpos (sub_nonpos.mpr h)]
          linarith only [hq]
        · rw [abs_of_nonneg (sub_nonneg.mpr h)]
          linarith only [hp]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (le_abs_self _) hn).trans
        (mul_le_mul_of_nonneg_right (by linarith only [ha,hb]) (abs_nonneg _))
  rw [abs_div,abs_div,abs_of_pos (by positivity : 0 < 2*u),
    abs_of_pos (by positivity : 0 < 2*v),← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [he]

variable (ν : CriticalState) {U V : Finset Site}

theorem pattern_ordered : OrderedMinor (Entropy.Transfer.pair ν.val U V) := by
  intro u u' v v' hu hv
  simpa only [inf_eq_left.mpr hu,inf_eq_right.mpr hv,sup_eq_right.mpr hu,
    sup_eq_left.mpr hv,Entropy.Transfer.pair] using pattern_lattice ν u u' v' v

private theorem oriented_le (hp : ∀ u v, 0 < Entropy.Transfer.pair ν.val U V u v)
    (u : Pattern U) (v : Pattern V) :
    Entropy.Transfer.pair ν.val U V u v *
        Entropy.Transfer.pair ν.val U V (plusPattern U) (reversePattern (plusPattern V)) ≤
      Entropy.Transfer.pair ν.val U V (plusPattern U) (plusPattern V) *
        Entropy.Transfer.pair ν.val U V u (reversePattern v) := by
  let P := Entropy.Transfer.pair ν.val U V
  let i := plusPattern U
  let j := plusPattern V
  have hs (a : Pattern U) (b : Pattern V) : P (reversePattern a) (reversePattern b) = P a b :=
    pattern_joint_flip ν a b
  have ht (a : Pattern U) (b : Pattern V) : P (reversePattern a) b = P a (reversePattern b) :=
    pattern_joint_flip_left ν a b
  have h := (pattern_ordered ν).crossRatioBound hp (le_refl _)
    u (reversePattern u) v (reversePattern v)
  change P u v * P (reversePattern u) (reversePattern v) ≤
    P (reversePattern i) (reversePattern j) * P i j /
      (P (reversePattern i) j * P i (reversePattern j)) *
      (P u (reversePattern v) * P (reversePattern u) v) at h
  rw [hs,hs,ht,ht,div_mul_eq_mul_div,le_div_iff₀ (mul_pos (hp _ _) (hp _ _))] at h
  apply le_of_sq_le_sq _ (mul_pos (hp _ _) (hp _ _)).le
  rw [mul_pow,mul_pow]
  simpa only [sq] using h

/-- Every odd density is controlled by the all-positive density in the
same pair of regions, even if those regions are very sparse. -/
theorem oddBias_extreme (h : ∀ (u : Pattern U) (v : Pattern V),
      ν.val.toMeasure.real (cylinder u ∩ cylinder v) ∈
        Set.Icc ((1/2)*ν.val.toMeasure.real (cylinder u)*ν.val.toMeasure.real (cylinder v))
          (2*ν.val.toMeasure.real (cylinder u)*ν.val.toMeasure.real (cylinder v)))
    (u : Pattern U) (v : Pattern V) :
    |oddBias ν u v| ≤ 4 * |oddBias ν (plusPattern U) (plusPattern V)| := by
  have hp (u : Pattern U) (v : Pattern V) : 0 < Entropy.Transfer.pair ν.val U V u v :=
    lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) (Report.pattern_positive ν u))
      (Report.pattern_positive ν v)) (h u v).1
  let i := plusPattern U
  let j := plusPattern V
  have he := oriented_le ν hp u (reversePattern v)
  rw [reversePattern_reverse] at he
  have hb := (h u (reversePattern v)).2
  have hd := (h i (reversePattern j)).1
  have hflip (w : Pattern V) : ν.val.toMeasure.real (cylinder (reversePattern w)) =
      ν.val.toMeasure.real (cylinder w) := pattern_mass_flip ν w
  rw [hflip] at hb hd
  unfold oddBias
  rw [mul_assoc 2,mul_assoc 2]
  exact bias_extreme (mul_pos (Report.pattern_positive ν u) (Report.pattern_positive ν v))
    (mul_pos (Report.pattern_positive ν i) (Report.pattern_positive ν j))
    (add_nonneg measureReal_nonneg measureReal_nonneg)
    ((h u v).2.trans_eq (mul_assoc _ _ _)) (hb.trans_eq (mul_assoc _ _ _))
    (by linarith only [(h i j).1]) (by
      change _ ≤ ν.val.toMeasure.real (cylinder i ∩ cylinder (reversePattern j))
      linarith only [hd]) (oriented_le ν hp u v) he

end UniqueCFT.Mixing
end
