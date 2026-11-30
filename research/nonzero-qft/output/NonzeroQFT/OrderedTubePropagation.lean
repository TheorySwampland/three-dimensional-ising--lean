module

public import NonzeroQFT.OrderedTubePropagationLimit
public import NonzeroQFT.OrderedTubePropagationRectangle
public import NonzeroQFT.OrderedTubePropagationSegment
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Propagation from the real cube to the ordered tube

A one-variable rectangle first passes the smallness bound to a complex ball
about the cube's center. A second rectangle along a complex line gives the
bound locally near each point of the convex domain.
-/

@[expose] public section
noncomputable section

namespace NonzeroQFT

open Filter Set Complex
open scoped Topology

section AffineLine

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

private def rectangleExponent (a T : ℝ) : ℝ :=
  Real.sinh ((Real.pi / (2 * a)) * (T - 1)) / Real.sinh ((Real.pi / (2 * a)) * T)

private theorem rectangleExponent_pos {a T : ℝ} (ha : 0 < a) (hT : 1 < T) :
    0 < rectangleExponent a T := by
  have hfreq : 0 < Real.pi / (2 * a) := by positivity
  exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hfreq (sub_pos.mpr hT)))
    (Real.sinh_pos_iff.mpr (mul_pos hfreq (by linarith)))

private theorem angularRectangle_closure_subset {a T : ℝ} :
    closure (angularRectangle a T) ⊆ {w | w.re ∈ Icc (-a) a ∧ w.im ∈ Icc 0 T} :=
  closure_minimal (fun _ hw => ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩)
    ((isClosed_Icc.preimage continuous_re).inter (isClosed_Icc.preimage continuous_im))

private theorem norm_le_affine_rectangle {U : Set E} {c v : E} {F : E → H}
    {a T A M : ℝ} (ha : 0 < a) (hT : 1 < T) (hA : 0 ≤ A)
    (hF : DifferentiableOn ℂ F U)
    (hline : ∀ w : ℂ, w.re ∈ Icc (-a) a → w.im ∈ Icc 0 T → c + w • v ∈ U)
    (hglobal : ∀ z ∈ U, ‖F z‖ ≤ M)
    (hbottom : ∀ w : ℂ, w.re ∈ Icc (-a) a → w.im = 0 →
      ‖F (c + w • v)‖ ≤ M * Real.exp (-A)) :
    ‖F (c + I • v)‖ ≤ M * Real.exp (-(A * rectangleExponent a T)) := by
  let line (w : ℂ) : E := c + w • v
  have hmaps : MapsTo line (closure (angularRectangle a T)) U := fun w hw =>
    let hw' := angularRectangle_closure_subset hw
    hline w hw'.1 hw'.2
  have hdiff : Differentiable ℂ line := by
    dsimp only [line]
    fun_prop
  have hdiff' := (hF.comp hdiff.differentiableOn hmaps).diffContOnCl
  let freq := Real.pi / (2 * a)
  have hfreq : 0 < freq := by dsimp [freq]; positivity
  have hangle : freq * a = Real.pi / 2 := by
    dsimp [freq]
    field_simp
  have hI : I ∈ angularRectangle a T := by
    change I.re ∈ Ioo (-a) a ∧ I.im ∈ Ioo 0 T
    simp only [I_re, I_im, mem_Ioo]
    exact ⟨⟨neg_lt_zero.mpr ha, ha⟩, ⟨zero_lt_one, hT⟩⟩
  have h := norm_le_of_angular_rectangle_vector (by linarith : 0 < T) hfreq hangle hA hdiff'
    (fun w hw => hglobal _ (hmaps (frontier_subset_closure hw)))
    (fun w hw hw0 => hbottom w (angularRectangle_closure_subset (frontier_subset_closure hw)).1 hw0)
    (subset_closure hI)
  simpa only [Function.comp_apply, line, I_re, I_im, mul_zero, Real.cos_zero, one_mul,
    rectangleExponent, freq] using h

/-- A small bound on a ball propagates to every compact subset of an open convex set.
The exponent is independent of the holomorphic function and of both bounds. -/
theorem norm_le_on_compact_of_complex_ball {U K : Set E} (hU : IsOpen U)
    (hconv : Convex ℝ U) (hK : IsCompact K) (hKU : K ⊆ U)
    {c : E} (hc : c ∈ U) {r : ℝ} (hr : 0 < r) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {F : E → H}, DifferentiableOn ℂ F U → ∀ {M A : ℝ},
      0 ≤ M → 0 ≤ A → (∀ z ∈ U, ‖F z‖ ≤ M) →
      (∀ z ∈ Metric.ball c r, ‖F z‖ ≤ M * Real.exp (-A)) →
      ∀ z ∈ K, ‖F z‖ ≤ M * Real.exp (-(A * θ)) := by
  classical
  have hgeometry (x : K) := exists_complex_line_rectangle hU hconv hc (hKU x.property) hr
  choose a T δ ha hT hδ hrect using hgeometry
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball (x : E) (δ x))
    (fun _ => Metric.isOpen_ball) fun x hx =>
      mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ ⟨x, hx⟩)⟩
  have hlower (t : Finset K) : ∃ θ : ℝ, 0 < θ ∧ ∀ x ∈ t, θ ≤ rectangleExponent (a x) (T x) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | insert x t _ ih =>
      obtain ⟨θ, hθ, hθt⟩ := ih
      refine ⟨min θ (rectangleExponent (a x) (T x)),
        lt_min hθ (rectangleExponent_pos (ha x) (hT x)), ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hθt y hy)
  obtain ⟨θ, hθ, hθs⟩ := hlower s
  refine ⟨θ, hθ, ?_⟩
  intro F hF M A hM hA hglobal hsmall z hz
  obtain ⟨x, hxs, hzx⟩ := mem_iUnion₂.mp (hs hz)
  have hline := hrect x z hzx
  have h := norm_le_affine_rectangle (ha x) (hT x) hA hF
    (fun w hwre hwim => (hline w hwre hwim).1) hglobal
    (fun w hwre hw0 => hsmall _ ((hline w hwre ⟨hw0.ge, hw0.le.trans (by linarith [hT x])⟩).2 hw0))
  have hI : c + I • ((-I) • (z - c)) = z := by
    rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, add_sub_cancel]
  rw [hI] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hθs x hxs) hA))) hM)

end AffineLine

section RealCube

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [NormedSpace ℂ H]

private def realPoint (x : ι → ℝ) : ι → ℂ := fun i => (x i : ℂ)

private theorem norm_le_real_cube_ball {U : Set (ι → ℂ)} {c : ι → ℝ} {r : ℝ}
    (hc : Metric.ball (realPoint c) r ⊆ U)
    {F : (ι → ℂ) → H} (hF : DifferentiableOn ℂ F U) {M A : ℝ} (hA : 0 ≤ A)
    (hglobal : ∀ z ∈ U, ‖F z‖ ≤ M)
    (hreal : ∀ x : ι → ℝ, realPoint x ∈ Metric.ball (realPoint c) r →
      ‖F (realPoint x)‖ ≤ M * Real.exp (-A))
    {z : ι → ℂ} (hz : z ∈ Metric.ball (realPoint c) (r / 4)) :
    ‖F z‖ ≤ M * Real.exp (-(A * rectangleExponent 1 2)) := by
  let u := realPoint (fun i => (z i).re)
  let v := realPoint (fun i => (z i).im)
  have hz' : ‖z - realPoint c‖ < r / 4 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hz
  have hu : ‖u - realPoint c‖ ≤ ‖z - realPoint c‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    refine le_trans ?_ (norm_le_pi_norm (z - realPoint c) i)
    change ‖((z i).re : ℂ) - (c i : ℂ)‖ ≤ ‖z i - (c i : ℂ)‖
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm (z i - (c i : ℂ))
  have hv : ‖v‖ ≤ ‖z - realPoint c‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    refine le_trans ?_ (norm_le_pi_norm (z - realPoint c) i)
    change ‖((z i).im : ℂ)‖ ≤ ‖z i - (c i : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs]
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      Complex.abs_im_le_norm (z i - (c i : ℂ))
  have hrect (w : ℂ) (hwre : w.re ∈ Icc (-1 : ℝ) 1) (hwim : w.im ∈ Icc 0 2) :
      u + w • v ∈ Metric.ball (realPoint c) r := by
    have hw : ‖w‖ ≤ 3 := calc
      ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      _ ≤ 3 := by
        rw [abs_of_nonneg hwim.1]
        linarith [abs_le.mpr hwre, hwim.2]
    rw [Metric.mem_ball, dist_eq_norm,
      show u + w • v - realPoint c = (u - realPoint c) + w • v by abel]
    calc
      _ ≤ ‖u - realPoint c‖ + ‖w • v‖ := norm_add_le _ _
      _ ≤ ‖z - realPoint c‖ + 3 * ‖z - realPoint c‖ := by
        rw [norm_smul]
        exact add_le_add hu (mul_le_mul hw hv (norm_nonneg _) (by norm_num))
      _ < r := by linarith
  have hI : u + I • v = z := by
    funext i
    change ((z i).re : ℂ) + I * ((z i).im : ℂ) = z i
    rw [mul_comm I, Complex.re_add_im]
  rw [← hI]
  refine norm_le_affine_rectangle (by norm_num : 0 < (1 : ℝ)) (by norm_num : 1 < (2 : ℝ))
    hA hF (fun w hwr hwi => hc (hrect w hwr hwi)) hglobal ?_
  intro w hwr hw0
  have heq : u + w • v = realPoint (fun i => (z i).re + w.re * (z i).im) := by
    funext i
    apply Complex.ext <;> simp [u, v, realPoint, Complex.mul_re, Complex.mul_im, hw0]
  rw [heq]
  apply hreal _
  rw [← heq]
  exact hrect w hwr ⟨hw0.ge, hw0.le.trans (by norm_num)⟩

/-- A small bound on a real cube propagates to every compact subset of the complex
convex domain, with an exponent depending only on the geometry. This is (A40)
written with a real-cube bound of `M * exp (-A)`. -/
theorem norm_le_on_compact_of_real_cube {U K : Set (ι → ℂ)} (hU : IsOpen U)
    (hconv : Convex ℝ U) (hK : IsCompact K) (hKU : K ⊆ U)
    {c : ι → ℝ} {r : ℝ} (hr : 0 < r) (hc : Metric.ball (fun i => (c i : ℂ)) r ⊆ U) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {F : (ι → ℂ) → H}, DifferentiableOn ℂ F U → ∀ {M A : ℝ},
      0 ≤ M → 0 ≤ A → (∀ z ∈ U, ‖F z‖ ≤ M) →
      (∀ x : ι → ℝ, (fun i => (x i : ℂ)) ∈ Metric.ball (fun i => (c i : ℂ)) r →
        ‖F (fun i => (x i : ℂ))‖ ≤ M * Real.exp (-A)) →
      ∀ z ∈ K, ‖F z‖ ≤ M * Real.exp (-(A * θ)) := by
  obtain ⟨θ, hθ, hprop⟩ := norm_le_on_compact_of_complex_ball (H := H) hU hconv hK hKU
    (hc (Metric.mem_ball_self hr)) (show 0 < r / 4 by positivity)
  have hθ₀ : 0 < rectangleExponent 1 2 := rectangleExponent_pos (by norm_num) (by norm_num)
  refine ⟨rectangleExponent 1 2 * θ, mul_pos hθ₀ hθ, ?_⟩
  intro F hF M A hM hA hglobal hreal z hz
  rw [← mul_assoc]
  exact hprop hF hM (mul_nonneg hA hθ₀.le) hglobal
    (fun _ hx => norm_le_real_cube_ball hc hF hA hglobal hreal hx) z hz

/-- The power form of (A40), including a real-cube bound of zero. -/
theorem norm_le_on_compact_of_real_cube_rpow {U K : Set (ι → ℂ)} (hU : IsOpen U)
    (hconv : Convex ℝ U) (hK : IsCompact K) (hKU : K ⊆ U)
    {c : ι → ℝ} {r : ℝ} (hr : 0 < r) (hc : Metric.ball (fun i => (c i : ℂ)) r ⊆ U) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ {F : (ι → ℂ) → H}, DifferentiableOn ℂ F U → ∀ {M m : ℝ},
      0 ≤ m → m ≤ M → (∀ z ∈ U, ‖F z‖ ≤ M) →
      (∀ x : ι → ℝ, (fun i => (x i : ℂ)) ∈ Metric.ball (fun i => (c i : ℂ)) r →
        ‖F (fun i => (x i : ℂ))‖ ≤ m) →
      ∀ z ∈ K, ‖F z‖ ≤ M * (m / M) ^ θ := by
  obtain ⟨θ, hθ, hprop⟩ := norm_le_on_compact_of_real_cube (H := H) hU hconv hK hKU hr hc
  refine ⟨θ, hθ, ?_⟩
  intro F hF M m hm hmM hglobal hreal z hz
  by_cases hm₀ : m = 0
  · subst m
    simp only [zero_div, Real.zero_rpow hθ.ne', mul_zero]
    have hlin : Tendsto (fun A : ℝ => A * θ) atTop atTop :=
      (tendsto_mul_const_atTop_of_pos hθ).mpr tendsto_id
    have hlim : Tendsto (fun A : ℝ => M * Real.exp (-(A * θ))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlin)).const_mul M
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with A hA
    exact hprop hF hmM hA hglobal
      (fun x hx => (hreal x hx).trans (mul_nonneg hmM (Real.exp_nonneg _))) z hz
  have hm' : 0 < m := lt_of_le_of_ne hm (Ne.symm hm₀)
  have hM : 0 < M := hm'.trans_le hmM
  have hratio : 0 < m / M := div_pos hm' hM
  have hA : 0 ≤ -Real.log (m / M) :=
    neg_nonneg.mpr (Real.log_nonpos hratio.le ((div_le_one hM).mpr hmM))
  have hsmall (x : ι → ℝ) (hx : (fun i => (x i : ℂ)) ∈ Metric.ball (fun i => (c i : ℂ)) r) :
      ‖F (fun i => (x i : ℂ))‖ ≤ M * Real.exp (-(-Real.log (m / M))) := by
    rw [neg_neg, Real.exp_log hratio, mul_comm M, div_mul_cancel₀ _ hM.ne']
    exact hreal x hx
  rw [Real.rpow_def_of_pos hratio]
  simpa only [neg_mul, neg_neg] using hprop hF hM.le hA hglobal hsmall z hz

/-- The global polynomial cutoff bound and double exponential real-cube error
give a holomorphic limit of the dyadic products on the entire convex tube. -/
theorem exists_holomorphic_limit_of_dyadic_real_cube [CompleteSpace H]
    {U : Set (ι → ℂ)} (hU : IsOpen U) (hconv : Convex ℝ U)
    {c : ι → ℝ} {r : ℝ} (hr : 0 < r) (hc : Metric.ball (fun i => (c i : ℂ)) r ⊆ U)
    {F : ℕ → (ι → ℂ) → H} (hF : ∀ j, DifferentiableOn ℂ (F j) U)
    {C D a b : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (ha : 0 < a) (hb : 0 < b)
    (hglobal : ∀ᶠ j in atTop, ∀ z ∈ U, ‖F (j + 1) z - F j z‖ ≤ C * D ^ j)
    (hreal : ∀ᶠ j in atTop, ∀ x : ι → ℝ,
      (fun i => (x i : ℂ)) ∈ Metric.ball (fun i => (c i : ℂ)) r →
      ‖F (j + 1) (fun i => (x i : ℂ)) - F j (fun i => (x i : ℂ))‖ ≤
        C * D ^ j * Real.exp (-(b * Real.exp (a * (4 : ℝ) ^ j)))) :
    ∃ G : (ι → ℂ) → H, DifferentiableOn ℂ G U ∧ TendstoLocallyUniformlyOn F G atTop U := by
  apply exists_holomorphic_limit_of_dyadic_double_exp hU hF ha hb
  intro K hKU hK
  obtain ⟨θ, hθ, hprop⟩ := norm_le_on_compact_of_real_cube (H := H) hU hconv hK hKU hr hc
  refine ⟨θ, hθ, ?_⟩
  filter_upwards [hglobal, hreal] with j hglobalj hrealj z hz
  rw [show θ * b * Real.exp (a * (4 : ℝ) ^ j) = b * Real.exp (a * (4 : ℝ) ^ j) * θ by ring]
  exact hprop ((hF (j + 1)).sub (hF j)) (mul_nonneg hC (pow_nonneg hD _))
    (mul_nonneg hb.le (Real.exp_nonneg _)) hglobalj hrealj z hz

end RealCube

end NonzeroQFT
end
