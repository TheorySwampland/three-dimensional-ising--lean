module

public import StressTensor.Charge.Shape.Algebra

/-! The annular profile is jointly continuous at t = 0 away from u = 0.
This supplies control even when the probe variables move with the scale. -/

@[expose] public section
noncomputable section
namespace StressTensor.Charge

open QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open scoped ContDiff

namespace Shape

private theorem radius_continuous : Continuous radius := by
  unfold radius
  fun_prop

private theorem angular_continuousAt (u v : Point 2) (hv : v ≠ 0) :
    ContinuousAt (fun p : Point 2 × Point 2 => angular p.1 p.2) (u, v) := by
  have hd : Continuous (fun p : Point 2 × Point 2 => p.1 ⬝ᵥ p.2) := by
    unfold dotProduct
    fun_prop
  have hr := (radius_pos_of_ne v hv).ne'
  exact (((((radius_continuous.comp continuous_snd).pow 2).continuousAt (x := (u, v))).inv₀
    (pow_ne_zero 2 hr)).mul (hd.pow 2).continuousAt).sub
      (continuousAt_const.mul ((radius_continuous.comp continuous_fst).pow 2).continuousAt)

private abbrev Args := ℝ × Point 2 × Point 2 × Point 2

private theorem regular_continuousAt (Δ : ℝ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (u x y : Point 2) (hu : u ≠ 0) :
    ContinuousAt (fun p : Args => regular Δ χ p.1 p.2.1 p.2.2.1 p.2.2.2) (0, u, x, y) := by
  let p₀ : Args := (0, u, x, y)
  let a : Args → Point 2 := fun p => p.1 ^ 2 • p.2.2.1
  let b : Args → Point 2 := fun p => e + p.1 ^ 2 • p.2.2.2
  let z : Args → Point 2 := fun p => p.1 • p.2.1
  let w : Args → Point 2 := fun p => p.2.1 - p.1 • p.2.2.1
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  have hz : Continuous z := by unfold z; fun_prop
  have hw : Continuous w := by unfold w; fun_prop
  have he : e ≠ 0 := by
    intro h
    have he₀ := congrFun h 0
    norm_num [e] at he₀
  have hw₀ : w p₀ ≠ 0 := by simpa [w, p₀] using hu
  have hab₀ : a p₀ - b p₀ ≠ 0 := by simpa [a, b, p₀] using he
  have hzb₀ : z p₀ - b p₀ ≠ 0 := by simpa [z, b, p₀] using he
  have hbz₀ : b p₀ - z p₀ ≠ 0 := by simpa [z, b, p₀] using he
  have hnum : ContinuousAt (fun p => radius (a p - b p) ^ (3 - 2 * Δ)) p₀ :=
    (radius_continuous.comp (ha.sub hb)).continuousAt.rpow_const
      (.inl (radius_pos_of_ne _ hab₀).ne')
  have hden : Continuous (fun p => radius (w p) ^ 3 * radius (z p - b p) ^ 3) :=
    ((radius_continuous.comp hw).pow 3).mul ((radius_continuous.comp (hz.sub hb)).pow 3)
  have hn := hnum.div hden.continuousAt (mul_ne_zero
    (pow_ne_zero 3 (radius_pos_of_ne _ hw₀).ne')
    (pow_ne_zero 3 (radius_pos_of_ne _ hzb₀).ne'))
  let V : Args → Point 2 := fun p => direction p.1 p.2.1 p.2.2.1 p.2.2.2
  have hV : ContinuousAt V p₀ :=
    ((Kelvin.inv_smooth hw₀).continuousAt.comp hw.continuousAt).add
      (continuous_fst.continuousAt.smul
        ((Kelvin.inv_smooth hbz₀).continuousAt.comp (f := fun p => b p - z p) (x := p₀)
          (hb.sub hz).continuousAt))
  have hV₀ : V p₀ ≠ 0 := by simpa [V, direction, p₀] using hu
  have hang : ContinuousAt (fun p : Args => angular p.2.1 (V p)) p₀ :=
    (angular_continuousAt u _ hV₀).comp (f := fun p : Args => (p.2.1, V p)) (x := p₀)
      ((continuous_fst.comp continuous_snd).continuousAt.prodMk_nhds hV)
  have hder : Continuous (fun p : Args => deriv χ (radius p.2.1 ^ 2)) :=
    (hχ.continuous_deriv (by simp)).comp
      ((radius_continuous.comp (continuous_fst.comp continuous_snd)).pow 2)
  exact hn.mul ((continuousAt_const.mul hder.continuousAt).mul hang)

theorem profile_eq_regular (Δ : ℝ) (χ : ℝ → ℝ) (t : ℝ) (u x y : Point 2) :
    profile Δ χ t u x y = regular Δ χ (max t 0) u x y := by
  rcases lt_or_ge 0 t with ht | ht
  · rw [max_eq_left ht.le, profile_pos Δ χ ht]
  rw [max_eq_right ht, profile, ite_eq_right ht.not_gt]
  by_cases hu : u = 0
  · simp [regular, hu, radius]
  exact (regular_zero Δ χ u x y hu).symm

end Shape

/-- Joint continuity on the entire zero-scale annulus, with either sign
of t allowed. No restriction is needed on the magnetic probe centers x,y. -/
theorem profile_continuousAt (Δ : ℝ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (u x y : Point 2) (hu : u ≠ 0) :
    ContinuousAt (fun p : ℝ × Point 2 × Point 2 × Point 2 =>
      profile Δ χ p.1 p.2.1 p.2.2.1 p.2.2.2) (0, u, x, y) := by
  simp only [Shape.profile_eq_regular]
  let m : ℝ × Point 2 × Point 2 × Point 2 → ℝ × Point 2 × Point 2 × Point 2 :=
    fun p => (max p.1 0, p.2)
  have hm : Continuous m := by unfold m; fun_prop
  have hr : ContinuousAt (fun p : ℝ × Point 2 × Point 2 × Point 2 =>
      Shape.regular Δ χ p.1 p.2.1 p.2.2.1 p.2.2.2) (m (0,u,x,y)) := by
    simpa only [m, max_self] using Shape.regular_continuousAt Δ hχ u x y hu
  exact hr.comp hm.continuousAt

/-- Measurability also holds on the full product space at each fixed
scale, including locations where a denominator vanishes. -/
theorem profile_measurable (Δ : ℝ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (t : ℝ) :
    Measurable (fun q : Point 2 × Point 2 × Point 2 => profile Δ χ t q.1 q.2.1 q.2.2) := by
  have hr := Shape.radius_continuous.measurable
  have hd := (hχ.continuous_deriv (by simp)).measurable
  have hi : Measurable Kelvin.inv := by unfold Kelvin.inv; fun_prop
  simp only [Shape.profile_eq_regular, Shape.regular, Shape.angular, Shape.direction, dotProduct]
  fun_prop

end StressTensor.Charge
end
