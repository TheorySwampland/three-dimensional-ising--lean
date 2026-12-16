module

public import UniqueCFT.Entropy.Roll.Result
public import UniqueCFT.Entropy.Repair.CapAverage

/-! Conversion to physical arc length. The estimate uses a shear of
the two radius variables with determinant one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll

open ArcLoop Metric Real Set MeasureTheory Filter
open scoped Interval

variable {S : Finset Site → ℝ} {M N R r κ a b β ℓ : ℝ} {P : Set ℂ}

/-- The interior reading without the circumference factor. -/
def interior (S : Finset Site → ℝ) (N R r ψ β : ℝ) :=
  ∫ φ in Ioc (β/2) (π-β/2), capSample S N R r id ψ φ

theorem interior_eq (h : StripEntropy S M) (g : Gap (N*R+N*r) (N*r))
    (b : ℝ) (hβ : β ≤ π) :
    interior S N R r b β = ((measureLoop h g).cap b).interior β := by
  rw [Geometry.Cap.interior, intervalIntegral.integral_of_le (by linarith : β/2 ≤ π-β/2)]
  rfl

theorem interior_rate (S : Finset Site → ℝ) (N R r b β : ℝ) :
    rate S (N*R+N*r) (N*r) b β = (R+r) * interior S N R r b β := by
  rw [rate, price, interior, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with φ
  rw [capSample, id_eq]
  ring

theorem interior_measurable {X : Type*} [MeasurableSpace X] (h : StripEntropy S M)
    {n x y p : X → ℝ} (hn : Measurable n) (hx : Measurable x) (hy : Measurable y)
    (hp : Measurable p) (β : ℝ) :
    Measurable (fun z => interior S (n z) (x z) (y z) (p z) β) := by
  have hf := capSample_measurable h hn hx hy (f := id) measurable_id
  have hm : Measurable (fun z : X × ℝ =>
      capSample S (n z.1) (x z.1) (y z.1) id (p z.1) z.2) :=
    hf.comp ((measurable_fst.prodMk (hp.comp measurable_fst)).prodMk measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right.measurable

theorem interior_bound (hm : SiteBound S M) (N R r b β : ℝ) :
    |interior S N R r b β| ≤ |N^2*r| * (M+M) * volume.real (Ioc (β/2) (π-β/2)) := by
  rw [interior, ← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top
  intro φ _
  rw [Real.norm_eq_abs]
  exact capSample_bound hm _ _ _ _ _ _

theorem interior_nonneg (h : StripEntropy S M) (hn : 0 < N) (hr : 0 < r)
    (hg : r ≤ 2*R) (hb : b ∈ Icc 0 (π/2)) (hβ : 0 ≤ β) :
    0 ≤ interior S N R r b β := by
  unfold interior
  apply setIntegral_nonneg measurableSet_Ioc
  intro φ hφ
  have ht : φ ∈ Icc (0:ℝ) π := ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
    (mul_nonneg (mul_nonneg (sq_nonneg N) hr.le)
      ((Gap.scaled hn hr hg).deficit h.submod h.site hb ht).1)

theorem transform (S : Finset Site → ℝ) (N R r κ b β ℓ : ℝ) (hd : 0 < R+r) :
    (∫ s in (b-ℓ/(R+r))..b, rate S (N*R+N*r) (radius (N*R+N*r) (N*r) κ b s) b β) =
      ∫ x in (0:ℝ)..ℓ, interior S N (R-κ*x) (r+κ*x) b β := by
  let f (x : ℝ) := interior S N (R-κ*x) (r+κ*x) b β
  have he (s : ℝ) : rate S (N*R+N*r) (radius (N*R+N*r) (N*r) κ b s) b β =
      (R+r) * f ((R+r)*(b-s)) := by
    unfold f
    have ht := interior_rate S N (R-κ*((R+r)*(b-s))) (r+κ*((R+r)*(b-s))) b β
    rw [show N*(R-κ*((R+r)*(b-s))) + N*(r+κ*((R+r)*(b-s))) = N*R+N*r by ring,
      show N*(r+κ*((R+r)*(b-s))) = radius (N*R+N*r) (N*r) κ b s by unfold radius; ring,
      show R-κ*((R+r)*(b-s)) + (r+κ*((R+r)*(b-s))) = R+r by ring] at ht
    exact ht
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun y => f ((R+r)*y)) b,
    sub_self, sub_sub_cancel, ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left,
    mul_zero, mul_div_cancel₀ _ hd.ne']

/-- Rolling an arc with a terminal enlargement of κℓ. The first term
on the right is the conditional information of the initial short arc
with that single extra disk. -/
theorem physical (h : StripEntropy S M) (hn : 0 < N) (hd : 0 < R+r) (hr : 0 < r)
    (hk : 0 < κ) (hβ : 0 ≤ β) (hβ' : β ≤ κ)
    (hℓ : 0 ≤ ℓ) (hg : r+κ*ℓ ≤ 2*(R-κ*ℓ)) (ha : 0 ≤ a)
    (hu : a ≤ b-ℓ/(R+r)) (hb : b ≤ π/2) (hw : Window P)
    (hp : P ⊆ region (N*R+N*r) (N*r) 0 a)
    (hi : ∀ s ∈ Ioo (b-ℓ/(R+r)) b, P ∩ body (N*R+N*r) (N*r) κ a b s ⊆
      ball (orbit (N*R+N*r) a) (N*r)) :
    Geometry.conditional (Geometry.planeReading S) (ball (orbit (N*R+N*r) a) (N*r))
      (region (N*R+N*r) (N*r) a b) P ≤
    Geometry.conditional (Geometry.planeReading S) (ball (orbit (N*R+N*r) a) (N*r))
      (body (N*R+N*r) (N*r) κ a b (b-ℓ/(R+r))) P +
      ∫ x in (0:ℝ)..ℓ, interior S N (R-κ*x) (r+κ*x) b β := by
  have ht := sub_le_self b (div_nonneg hℓ hd.le)
  have g : Gap (N*R+N*r) (radius (N*R+N*r) (N*r) κ b (b-ℓ/(R+r))) := by
    have hx := Gap.scaled hn (add_pos_of_pos_of_nonneg hr (mul_nonneg hk.le hℓ)) hg
    rw [show N*(R-κ*ℓ) + N*(r+κ*ℓ) = N*R+N*r by ring] at hx
    rw [radius, sub_sub_cancel, show N*r + κ*(N*R+N*r)*(ℓ/(R+r)) = N*(r+κ*ℓ) by
      field_simp]
    exact hx
  rw [← transform S N R r κ b β ℓ hd]
  exact comparison g (mul_pos hn hr) hk hβ hβ' ha hu ht hb h hw hp hi

end UniqueCFT.Entropy.Sweep.Roll
end
