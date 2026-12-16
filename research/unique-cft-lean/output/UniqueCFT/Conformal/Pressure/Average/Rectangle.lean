module

public import UniqueCFT.Conformal.Pressure.Average.Basic
import Mathlib.Analysis.Complex.CauchyIntegral

/-! A Cauchy rectangle translates the energy of an interval average to its endpoints. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Diamond.Domain Geometry.Wedge Filter Set MeasureTheory Complex
open scoped InnerProductSpace ENNReal Topology Interval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : TubeAxis H} {U : Flow (Motion H)} {r : ℝ}
    (h : ∀ t : ℝ, ∀ x, A.act t x = U t x)
include h

theorem heat_shift {u : ℝ} (hu : 0 ≤ u) (t : ℝ) (x : H) :
    A.act ((t : ℂ) + u * I) x = heat A u (U t x) := by
  rw [add_comm]
  refine ((A.upper x).shift (show 0 ≤ (t : ℂ).im by simp)).unique
    (A.upper (U t x)) (fun s => ?_) (show 0 ≤ (vertical u).im by simpa using hu)
  rw [← ofReal_add, h, h, U.add]
  rfl

theorem heat_commute {u : ℝ} (hu : 0 ≤ u) (t : ℝ) (x : H) :
    heat A u (U t x) = U t (heat A u x) := by
  refine (A.upper (U t x)).unique
    ((A.upper x).map (U t).toContinuousLinearEquiv.toContinuousLinearMap
      (fun y => (U t).norm_map y |>.le)) (fun s => ?_)
    (show 0 ≤ (vertical u).im by simpa using hu)
  change A.act s (U t x) = U t (A.act s x)
  rw [h, h]
  exact DFunLike.congr_fun (U.commute s t).eq x

omit h in
theorem heat_continuous (A : TubeAxis H) (x : H) :
    ContinuousOn (fun u => heat A u x) (Ici 0) := by
  exact (A.upper x).cont.comp (show Continuous vertical by unfold vertical; fun_prop).continuousOn
    (fun u hu => by simpa [vertical] using (show 0 ≤ u from hu))

variable [CompleteSpace H]

theorem heat_rectangle (hr : 0 < r) {u : ℝ} (hu : 0 < u) (x : H) :
    r • (heat A u (average U r x) - average U r x) =
      I • ∫ y : ℝ in 0..u, heat A y (U r x - x) := by
  have he : (∫ t : ℝ in 0..r, A.act (t + (0 : ℝ) * I) x) -
      (∫ t : ℝ in 0..r, A.act (t + u * I) x) +
      I • (∫ y : ℝ in 0..u, A.act (r + y * I) x) -
      I • (∫ y : ℝ in 0..u, A.act ((0 : ℝ) + y * I) x) = 0 := by
    refine integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      (fun z => A.act z x) ⟨0,0⟩ ⟨r,u⟩ ((A.upper x).cont.mono ?_) ((A.upper x).hol.mono ?_)
    · intro z hz
      have hv : z.im ∈ [[0,u]] := hz.2
      rw [uIcc_of_le hu.le] at hv
      exact hv.1
    · intro z hz
      have hv : min 0 u < z.im := hz.2.1
      rwa [min_eq_left hu.le] at hv
  have hv (t : ℝ) : (∫ y : ℝ in 0..u, A.act (t + y * I) x) =
      ∫ y : ℝ in 0..u, heat A y (U t x) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hu.le] at hy
    exact heat_shift h hy.1 t x
  rw [hv, hv, U.zero] at he
  have hd (w : H) : IntervalIntegrable (fun y => heat A y w) volume 0 u :=
    ((heat_continuous A w).mono (by rw [uIcc_of_le hu.le]; exact Icc_subset_Ici_self)).intervalIntegrable
  simp_rw [ofReal_zero, zero_mul, add_zero, h, heat_shift h hu.le] at he
  have hm : heat A u (r • average U r x) = r • heat A u (average U r x) :=
    ((heat A u).restrictScalars ℝ).map_smul _ _
  rw [(heat A u).intervalIntegral_comp_comm ((continuous_orbit h x).intervalIntegrable _ _),
      ← mul_average hr, hm] at he
  simp_rw [map_sub]
  rw [intervalIntegral.integral_sub (hd _) (hd _), smul_sub, smul_sub]
  change _ - _ + _ - I • (∫ y in 0..u, heat A y x) = 0 at he
  apply sub_eq_zero.mp
  refine Eq.trans ?_ ((congrArg Neg.neg he).trans neg_zero)
  abel

end UniqueCFT.Entropy.Pressure
end
