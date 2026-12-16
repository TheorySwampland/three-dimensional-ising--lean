module

public import UniqueCFT.Selection.Loop.RollLaw
public import UniqueCFT.Entropy.Roll.Remote
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A translation of the logarithmic lattice scale is absorbed by
an exact affine change of the first contact label. Its Jacobian
cancels the extra scale factor in the radial density. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop.Remote

open Real Set MeasureTheory Entropy Entropy.Sweep Roll.Guard

def radial (S : Finset Site → ℝ) (N y c r : ℝ) :=
  N^2*r*remoteLoss S y c (N*r)

variable {S : Finset Site → ℝ} {M N T y c r v Y d D ε : ℝ}

theorem radial_measurable {X : Type*} [MeasurableSpace X]
    {n u : X → ℝ} (hn : Measurable n) (hu : Measurable u)
    (S : Finset Site → ℝ) (y c : ℝ) :
    Measurable (fun x => radial S (n x) y c (u x)) :=
  ((hn.pow_const 2).mul hu).mul ((remote_measurable S y c).comp (hn.mul hu))

theorem radial_nonneg (hs : Submodular S) (hn : 0 < N) (hc : 0 < c) (hr : 0 < r) (y : ℝ) :
    0 ≤ radial S N y c r :=
  mul_nonneg (mul_nonneg (sq_nonneg N) hr.le) (remote_nonneg hs hc (mul_pos hn hr) y)

theorem radial_bound (hs : SiteBound S M) (hn : N ∈ Icc 0 D) (hr : r ∈ Icc 0 5)
    (y c : ℝ) : |radial S N y c r| ≤ D^2*5*(2*M) := by
  rw [radial,abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg N) hr.1)]
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ hn.1 hn.2 2) hr.2 hr.1 (sq_nonneg D))
    (loss_bound hs _ _) (abs_nonneg _) (mul_nonneg (sq_nonneg D) (by norm_num))

theorem radial_integrable (hs : SiteBound S M) (hn : 0 < N) (y c : ℝ) :
    IntegrableOn (radial S N y c) (Ioc (1/8) 5) := by
  have hm : Measurable (radial S N y c) :=
    radial_measurable measurable_const measurable_id S y c
  apply Integrable.of_bound hm.aestronglyMeasurable (N^2*5*(2*M))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Real.norm_eq_abs]
  exact radial_bound hs ⟨hn.le,le_rfl⟩ ⟨by linarith only [hr.1],hr.2⟩ y c

theorem exp_range (hv : v ∈ Icc (-1:ℝ) 1) : exp v ∈ Icc (1/3:ℝ) 3 := by
  have hu := exp_le_exp.mpr hv.1
  rw [exp_neg] at hu
  refine ⟨le_trans ?_ hu,(exp_le_exp.mpr hv.2).trans exp_one_lt_three.le⟩
  rw [one_div]
  exact (inv_anti₀ (exp_pos _) exp_one_lt_three.le)

private theorem affine (f : ℝ → ℝ) (a b A B : ℝ) :
    (∫ x in A..B, a*f (a*x+b)) = ∫ u in (a*A+b)..(a*B+b), f u := by
  rw [intervalIntegral.integral_const_mul,← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_left (fun u => f (u+b)),
    intervalIntegral.integral_comp_add_right]

theorem radial_change (S : Finset Site → ℝ) (T v y c Y d : ℝ) :
    (∫ x in Icc (23/8:ℝ) (25/8), radial S (exp (T+v)) y c ((x-Y)/2-d)) =
      2*(∫ r in (exp v*((23/8-Y)/2-d))..(exp v*((25/8-Y)/2-d)),
        radial S (exp T) y c r) := by
  let a := exp v / 2
  let b := -exp v * (Y/2+d)
  have hq (x : ℝ) : exp v*((x-Y)/2-d) = a*x+b := by unfold a b; ring
  have he (x : ℝ) : radial S (exp (T+v)) y c ((x-Y)/2-d) =
      2*(a*radial S (exp T) y c (a*x+b)) := by
    rw [← hq,radial,radial,exp_add,mul_assoc (exp T) (exp v)]
    unfold a
    ring
  simp_rw [he]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
    (show (23:ℝ)/8 ≤ 25/8 by norm_num),intervalIntegral.integral_const_mul 2,
    affine,hq,hq]

theorem radial_x (hs : StripEntropy S M) (hc : 0 < c)
    (hv : v ∈ Icc (-1:ℝ) 1) (hY : Y ∈ Icc (7/8:ℝ) (9/8)) (hd : d ∈ Icc 0 (1/8))
    (he : (∫ r in Ioc (1/8) 5, radial S (exp T) y c r) ≤ ε) :
    (∫ x in Icc (23/8:ℝ) (25/8), radial S (exp (T+v)) y c ((x-Y)/2-d)) ≤ 2*ε := by
  obtain ⟨hl,hu⟩ := exp_range hv
  have hx : (3:ℝ)/4 ≤ (23/8-Y)/2-d := by linarith only [hY.2,hd.2]
  have hy : (25/8-Y)/2-d ≤ (9:ℝ)/8 := by linarith only [hY.1,hd.1]
  have ha : (1:ℝ)/8 ≤ exp v*((23/8-Y)/2-d) := by
    linarith only [hl,mul_le_mul_of_nonneg_left hx (exp_pos v).le]
  have hb : exp v*((25/8-Y)/2-d) ≤ (5:ℝ) := by
    linarith only [hu,mul_le_mul_of_nonneg_left hy (exp_pos v).le]
  have hab : exp v*((23/8-Y)/2-d) ≤ exp v*((25/8-Y)/2-d) :=
    mul_le_mul_of_nonneg_left (by linarith) (exp_pos v).le
  rw [radial_change,intervalIntegral.integral_of_le hab]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ he) zero_le_two
  apply setIntegral_mono_set (radial_integrable hs.site (exp_pos T) y c) _
    (Ioc_subset_Ioc ha hb).eventuallySubset
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact radial_nonneg hs.submod (exp_pos T) hc (by linarith only [hr.1]) y

end UniqueCFT.Selection.Loop.Remote
end
