module

public import NonzeroQFT.AngularInsertionHeight
public import NonzeroQFT.OrderedTubePropagation
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Identification of the two-insertion cutoff limit with the prescribed ordered
tube scalar, using strong convergence on the real interval. -/

@[expose] public section
noncomputable section
namespace NonzeroQFT

open Complex Filter Function Metric Set
open scoped Topology ComplexConjugate

/-- Folding the side links into the endpoint packets transfers the actual
strong cutoff convergence at a real angle to the scalar matrix element. -/
theorem tendsto_angularInsertion_real {H I : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {l : Filter I}
    (v w : ℂ → H) (Q₁ Q₂ Q₃ : ℂ → H →L[ℂ] H) (A : I → H →L[ℂ] H)
    (hA : ∀ j, IsSelfAdjoint (A j)) (x : ℝ) {v' w' : H}
    (hv : Tendsto (fun j => A j ((Q₁ x).adjoint (v (-x)))) l (𝓝 v'))
    (hw : Tendsto (fun j => A j (Q₃ x (w x))) l (𝓝 w')) :
    Tendsto (fun j => angularInsertion v w Q₁ Q₂ Q₃ (A j) x) l (𝓝 (inner ℂ v' (Q₂ x w'))) := by
  apply (hv.inner (𝕜 := ℂ) (((Q₂ x).continuous.tendsto _).comp hw)).congr
  intro j
  simp only [angularInsertion, Complex.conj_ofReal, ← (Q₁ (x : ℂ)).adjoint_inner_left]
  exact (hA j).isSymmetric _ _

/-- The double-exponential real error and the polynomial cutoff bound
construct a holomorphic angular limit before identifying its trace. -/
theorem exists_angular_cutoff_limit_of_real
    {U : Set ℂ} (hU : IsOpen U) (hconv : Convex ℝ U) {r : ℝ}
    (hr : 0 < r) (hball : ball (0 : ℂ) r ⊆ U)
    {F : ℕ → ℂ → ℂ} (hF : ∀ j, DifferentiableOn ℂ (F j) U)
    {C D a b : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (ha : 0 < a) (hb : 0 < b)
    (hglobal : ∀ᶠ j in atTop, ∀ z ∈ U, ‖F (j+1) z - F j z‖ ≤ C * D^j)
    (hreal : ∀ᶠ j in atTop, ∀ x : ℝ, |x| < r → ‖F (j+1) x - F j x‖ ≤
      C * D^j * Real.exp (-(b * Real.exp (a * (4 : ℝ)^j)))) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧ TendstoLocallyUniformlyOn F G atTop U := by
  let ev := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Unit => ℂ) ()
  let V := ev ⁻¹' U
  let L := fun z : ℂ => fun _ : Unit => z
  have hV : IsOpen V := hU.preimage ev.continuous
  have hcv : Convex ℝ V := hconv.linear_preimage (ev.restrictScalars ℝ).toLinearMap
  have hmap : MapsTo ev V U := fun _ hx => hx
  have hsmall : ball (fun _ : Unit => ((0 : ℝ) : ℂ)) r ⊆ V := by
    intro z hz
    exact hball (mem_ball_zero_iff.mpr ((norm_le_pi_norm z ()).trans_lt
      (by change z ∈ ball (0 : Unit → ℂ) r at hz; exact mem_ball_zero_iff.mp hz)))
  obtain ⟨G,hG,hlim⟩ := exists_holomorphic_limit_of_dyadic_real_cube
    (c := fun _ : Unit => 0) hV hcv hr hsmall
    (fun j => (hF j).comp ev.differentiable.differentiableOn hmap) hC hD ha hb
    (hglobal.mono fun j hj z hz => hj _ hz)
    (hreal.mono fun j hj x hx => hj (x ()) (by
      have hx' : ‖fun i => (x i : ℂ)‖ < r := by
        change (fun i => (x i : ℂ)) ∈ ball (0 : Unit → ℂ) r at hx
        exact mem_ball_zero_iff.mp hx
      exact (show |x ()| ≤ ‖fun i => (x i : ℂ)‖ by
        simpa using norm_le_pi_norm (fun i => (x i : ℂ)) ()).trans_lt hx'))
  have hL : Differentiable ℂ L := differentiable_pi.mpr fun _ => differentiable_id
  have hLV : MapsTo L U V := fun _ hx => hx
  have hg : DifferentiableOn ℂ (G ∘ L) U := hG.comp hL.differentiableOn hLV
  have H : TendstoLocallyUniformlyOn F (G ∘ L) atTop U :=
    hlim.comp L hLV hL.continuous.continuousOn
  exact ⟨G ∘ L,hg,H⟩

/-- A dyadic sequence with the polynomial bound (A45) on a convex angular domain
and the double exponential difference bound (A46) on a real interval converges
locally uniformly to the prescribed holomorphic scalar with that real trace. -/
theorem tendstoLocallyUniformlyOn_angular_cutoff_of_real
    {U : Set ℂ} (hU : IsOpen U) (hconv : Convex ℝ U) {r : ℝ}
    (hr : 0 < r) (hball : ball (0 : ℂ) r ⊆ U)
    {F : ℕ → ℂ → ℂ} {S : ℂ → ℂ} (hF : ∀ j, DifferentiableOn ℂ (F j) U)
    (hS : DifferentiableOn ℂ S U) {C D a b : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (ha : 0 < a) (hb : 0 < b)
    (hglobal : ∀ᶠ j in atTop, ∀ z ∈ U, ‖F (j+1) z - F j z‖ ≤ C * D^j)
    (hreal : ∀ᶠ j in atTop, ∀ x : ℝ, |x| < r → ‖F (j+1) x - F j x‖ ≤
      C * D^j * Real.exp (-(b * Real.exp (a * (4 : ℝ)^j))))
    (htrace : ∀ x : ℝ, |x| < r → Tendsto (fun j => F j x) atTop (𝓝 (S x))) :
    TendstoLocallyUniformlyOn F S atTop U := by
  obtain ⟨G,hg,H⟩ := exists_angular_cutoff_limit_of_real hU hconv hr hball hF
    hC hD ha hb hglobal hreal
  have hzero : (0 : ℂ) ∈ U := hball (mem_ball_self hr)
  have hne : MapsTo Complex.ofReal {(0 : ℝ)}ᶜ {(0 : ℂ)}ᶜ := fun _ hx he => hx (by simpa using he)
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    simpa only [ofReal_zero] using
      (Complex.continuous_ofReal.continuousWithinAt (x := (0 : ℝ))).tendsto_nhdsWithin hne
  apply H.congr_right
  apply (hg.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq
    (hS.analyticOnNhd hU) hconv.isPreconnected hzero
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℝ) hr)] with x hx
  have hx' : |x| < r := by simpa using hx
  exact tendsto_nhds_unique (H.tendsto_at (hball (by simpa using hx'))) (htrace x hx')

private theorem dyadic_bottom_error {F : ℕ → ℂ} {L : ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hl : Tendsto F atTop (𝓝 L))
    (hd : ∀ j, ‖F (j+1) - F j‖ ≤ C * 4^j * Real.exp (-Real.exp (4^j))) (n : ℕ) :
    ‖F n - L‖ ≤ (∑' j : ℕ, C * 4^j * Real.exp (-(Real.exp (4^j)/2))) *
      Real.exp (-(Real.exp (4^n)/2)) := by
  let d := fun j : ℕ => C * 4^j * Real.exp (-(Real.exp (4^j)/2))
  let m := Real.exp (-(Real.exp (4^n)/2))
  have hs : Summable d := by
    simpa only [d, one_mul, one_div, inv_mul_eq_div] using
      summable_dyadic_double_exp (a := 1) (b := 1/2) (by norm_num) (by norm_num) C 4
  have hd₀ (j : ℕ) : 0 ≤ d j := by dsimp [d]; positivity
  have hm : 0 ≤ m := Real.exp_nonneg _
  have hb (j : ℕ) : dist (F (n+j)) (F (n+(j+1))) ≤ d (j+n) * m := by
    rw [dist_comm, dist_eq_norm]
    apply (hd (n+j)).trans
    rw [Nat.add_comm j n]
    dsimp only [d,m]
    rw [mul_assoc (C * _) (Real.exp _) (Real.exp _), ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hj : (4 : ℝ)^n ≤ 4^(n+j) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
    linarith [Real.exp_le_exp.mpr hj]
  have hs' := (summable_nat_add_iff n).mpr hs
  have hlim : Tendsto (fun j => F (n+j)) atTop (𝓝 L) := by
    simpa only [comp_def, Nat.add_comm n] using hl.comp (tendsto_add_atTop_nat n)
  have htt := dist_le_tsum_of_dist_le_of_tendsto₀ _ hb (hs'.mul_right m) hlim
  have htail : (∑' j : ℕ, d (j+n)) ≤ ∑' j, d j := by
    rw [← hs.sum_add_tsum_nat_add n]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hd₀ i)
  simpa only [Nat.add_zero, dist_eq_norm, hs'.tsum_mul_right] using
    htt.trans (by rw [hs'.tsum_mul_right]; exact mul_le_mul_of_nonneg_right htail hm)

/-- On an upper rectangle, convergence on the real bottom edge alone identifies
the locally uniform limit in its interior. The small real error follows by telescoping
the adjacent double-exponential bounds. Applying the rectangle estimate directly to
the error against the prescribed scalar avoids any continuation across the bottom. -/
theorem tendstoLocallyUniformlyOn_angular_rectangle_of_bottom
    {a freq T C : ℝ} (hfreq : 0 < freq) (ha : freq*a = Real.pi/2) (hT : 0 < T) (hC : 0 ≤ C)
    (F : ℕ → ℂ → ℂ) (S : ℂ → ℂ)
    (hF : ∀ j, DiffContOnCl ℂ (F j) (angularRectangle a T))
    (hS : DiffContOnCl ℂ S (angularRectangle a T))
    (hglobal : ∀ j z, z ∈ frontier (angularRectangle a T) → ‖F (j+1) z - F j z‖ ≤ C*4^j)
    (hbottom : ∀ j z, z ∈ frontier (angularRectangle a T) → z.im = 0 →
      ‖F (j+1) z - F j z‖ ≤ C*4^j * Real.exp (-Real.exp (4^j)))
    (htrace : ∀ z ∈ frontier (angularRectangle a T), z.im = 0 → Tendsto (fun j => F j z) atTop (𝓝 (S z))) :
    TendstoLocallyUniformlyOn F S atTop (angularRectangle a T) := by
  let U := angularRectangle a T
  have hopen : IsOpen U := (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)
  have hcompact : IsCompact (closure U) := by
    apply ((isCompact_Icc (a := -a) (b := a)).reProdIm
      (isCompact_Icc (a := (0 : ℝ)) (b := T))).of_isClosed_subset isClosed_closure
    exact closure_minimal (fun z hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩)
      ((isClosed_Icc.preimage continuous_re).inter (isClosed_Icc.preimage continuous_im))
  obtain ⟨C₀,h₀⟩ := hcompact.bddAbove_image (((hF 0).continuousOn.sub hS.continuousOn).norm)
  let A := ∑' j : ℕ, C * 4^j * Real.exp (-(Real.exp (4^j)/2))
  let M := max (max C C₀) A
  have hCM : C ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM : 0 ≤ M := hC.trans hCM
  have hmajor (j : ℕ) (z : ℂ) (hz : z ∈ frontier U) : ‖F j z - S z‖ ≤ M*5^j := by
    induction j with
    | zero =>
      simp only [pow_zero, mul_one]
      exact ((show ‖F 0 z-S z‖ ≤ C₀ from h₀ ⟨z,frontier_subset_closure hz,rfl⟩).trans
        ((le_max_right _ _).trans (le_max_left _ _)))
    | succ j ih =>
      calc
        _ ≤ ‖F (j+1) z - F j z‖ + ‖F j z - S z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ M*5^j+M*5^j := add_le_add ((hglobal j z hz).trans
          (mul_le_mul hCM (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) hM)) ih
        _ ≤ M*5^(j+1) := by rw [pow_succ]; nlinarith [mul_nonneg hM (show (0 : ℝ) ≤ 5^j by positivity)]
  let θ := fun z : ℂ => Real.cos (freq*z.re) * Real.sinh (freq*(T-z.im)) / Real.sinh (freq*T)
  have ht (z : ℂ) (hz : z ∈ U) : 0 < θ z := by
    have harg : freq*z.re ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
      rw [← ha, ← mul_neg]
      exact ⟨mul_lt_mul_of_pos_left hz.1.1 hfreq, mul_lt_mul_of_pos_left hz.1.2 hfreq⟩
    exact div_pos (mul_pos (Real.cos_pos_of_mem_Ioo harg)
      (Real.sinh_pos_iff.mpr (mul_pos hfreq (sub_pos.mpr hz.2.2)))) (Real.sinh_pos_iff.mpr (mul_pos hfreq hT))
  have hprop (j : ℕ) (z : ℂ) (hz : z ∈ U) :
      ‖F j z - S z‖ ≤ M * 5^j * Real.exp (-((Real.exp (4^j)/2)*θ z)) := by
    apply norm_le_of_angular_rectangle hT hfreq ha (by positivity) ((hF j).sub hS)
      (fun w hw => hmajor j w hw) _ (subset_closure hz)
    intro w hw hi
    apply (dyadic_bottom_error hC (htrace w hw hi) (fun j => hbottom j w hw hi) j).trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    exact (le_max_right _ _ : A ≤ M).trans (le_mul_of_one_le_right hM (one_le_pow₀ (by norm_num)))
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hopen).2
  intro K hKU hK
  by_cases hne : K.Nonempty
  · obtain ⟨z₀,hz₀,hmin⟩ := hK.exists_isMinOn hne (show Continuous θ by dsimp [θ]; fun_prop).continuousOn
    have hs := summable_dyadic_double_exp (a := 1) (b := θ z₀ / 2) (by norm_num) (half_pos (ht _ (hKU hz₀))) M 5
    apply tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hs.tendsto_atTop_zero.eventually_lt_const hε] with j hj z hz
    rw [dist_comm,dist_eq_norm]
    apply (hprop j z (hKU hz)).trans_lt
    apply lt_of_le_of_lt _ hj
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hM (by positivity))
    apply Real.exp_le_exp.mpr
    simp only [one_mul, neg_le_neg_iff]
    have hh := mul_le_mul_of_nonneg_left (hmin hz) (Real.exp_nonneg ((4 : ℝ)^j))
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact tendstoUniformlyOn_empty

section Insertion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "Op" => H →L[ℂ] H

/-- The two-middle-insertion cutoff matrix elements converge normally to the holomorphic
ordered moment with their real trace. In particular the height bound applies to that moment. -/
theorem angularInsertion_limit_of_real_trace
    {a freq b q₀ c B M : ℝ} (ha : 0 < a) (hfreq : 0 < freq) (hfreqa : freq*a = Real.pi/2)
    (hb : 0 < b) (hc : 0 < c) (hB : 0 < B) (hM : 1 ≤ M)
    (v w : ℂ → H) (Q₁ Q₂ Q₃ : ℂ → Op) (A : ℕ → Op)
    (hA : ∀ j, IsSelfAdjoint (A j)) (hR : ∀ j, ‖A j‖ ≤ angularCutoffRadius q₀ c B j)
    (hd : ∀ z ∈ closure (angularRectangle a (b+1)), DifferentiableAt ℂ v (-conj z) ∧
      DifferentiableAt ℂ w z ∧ DifferentiableAt ℂ Q₁ z ∧ DifferentiableAt ℂ Q₂ z ∧
      DifferentiableAt ℂ Q₃ z)
    (hlink : ∀ z ∈ closure (angularRectangle a (b+1)), ‖Q₁ z‖ ≤ 1 ∧ ‖Q₂ z‖ ≤ 1 ∧ ‖Q₃ z‖ ≤ 1)
    (hvw : ∀ z ∈ closure (angularRectangle a (b+1)), ‖v (-conj z)‖ ≤ M ∧ ‖w z‖ ≤ M)
    (hleft : ∀ (j : ℕ) (x : ℝ), (x : ℂ) ∈ frontier (angularRectangle a (b+1)) →
      ‖(A (j+1)-A j) ((Q₁ x).adjoint (v (-x)))‖ ≤
        (2*Real.sqrt B) * Real.exp (-c * Real.exp (angularCutoffRadius q₀ c B j ^ 2 / (16*B))))
    (hright : ∀ (j : ℕ) (x : ℝ), (x : ℂ) ∈ frontier (angularRectangle a (b+1)) →
      ‖(A (j+1)-A j) (Q₃ x (w x))‖ ≤
        (2*Real.sqrt B) * Real.exp (-c * Real.exp (angularCutoffRadius q₀ c B j ^ 2 / (16*B))))
    {S : ℂ → ℂ} (hS : DiffContOnCl ℂ S (angularRectangle a (b+1)))
    (htrace : ∀ x : ℝ, (x : ℂ) ∈ frontier (angularRectangle a (b+1)) →
      Tendsto (fun j => angularInsertion v w Q₁ Q₂ Q₃ (A j) x) atTop (𝓝 (S x))) :
    TendstoLocallyUniformlyOn (fun j => angularInsertion v w Q₁ Q₂ Q₃ (A j)) S
      atTop (angularRectangle a (b+1)) ∧
    ‖S (b*I)‖ ≤ (6*M^2*(angularCutoffRatio q₀ c * B)) *
      (1 + 20 * (1 + (freq*b - Real.log (1-Real.exp (-(2*freq)))))) := by
  let U := angularRectangle a (b+1)
  have hreg (j : ℕ) : DiffContOnCl ℂ (angularInsertion v w Q₁ Q₂ Q₃ (A j)) U := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    obtain ⟨hv,hw,h₁,h₂,h₃⟩ := hd z hz
    exact (differentiableAt_angularInsertion _ hv hw h₁ h₂ h₃).differentiableWithinAt
  obtain ⟨hg,hr⟩ := angularInsertion_dyadic_bounds hc hB hM v w Q₁ Q₂ Q₃ A hA hR hlink hvw hleft hright
  have hC : 0 ≤ 6*M^2*(angularCutoffRatio q₀ c*B) := by
    have := (zero_le_one.trans (angularCutoffRatio_one_le q₀ c))
    positivity
  have hlim := tendstoLocallyUniformlyOn_angular_rectangle_of_bottom hfreq hfreqa
    (by linarith : 0 < b + 1) hC _ S hreg hS hg hr (fun z hz hi => by
      have eq : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
      rw [← eq] at hz ⊢
      exact htrace _ hz)
  have hpt : (b : ℂ)*I ∈ U := by
    change _ ∈ Ioo _ _ ∧ _ ∈ Ioo _ _
    simpa [Complex.mul_re, Complex.mul_im] using
      And.intro (And.intro (neg_lt_zero.mpr ha) ha) (And.intro hb (by linarith : b < b+1))
  exact ⟨hlim,norm_angularInsertion_limit_at_height ha hfreq hfreqa hb hc hB hM v w Q₁ Q₂ Q₃ A
    hA hR hd hlink hvw hleft hright (hlim.tendsto_at hpt)⟩

end Insertion
end NonzeroQFT
end
