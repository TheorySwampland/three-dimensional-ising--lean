module

public import UniqueCFT.Selection.FiniteArm.Bound

/-!
# A lower estimate on a compact interval of physical apertures

The transfer from a limiting field is used only at a fixed positive
length and a fixed aperture. A finite number of these estimates and
angular monotonicity then give one late time on every compact interval.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set Real
open scoped Topology

/-- The lower bound holds locally uniformly in the positive aperture.
No relation between its lower endpoint and the starting time is imposed. -/
def LateLower (d : ℝ → ℝ → ℝ) (η C ν : ℝ) : Prop :=
  ∀ ε₀ : ℝ, 0 < ε₀ → ∀ᶠ t in atTop, ∀ ε ∈ Icc ε₀ η, -(C * ε ^ ν) ≤ d ε t

variable {d : ℝ → ℝ → ℝ} {η ε C ν : ℝ}

/-- A uniform lower estimate persists through all bounded time shifts.
Only a lower endpoint for the shifts is needed. -/
theorem LateLower.shift (h : LateLower d η C ν) (a : ℝ) {ε₀ : ℝ} (he : 0 < ε₀) :
    ∀ᶠ t in atTop, ∀ ε ∈ Icc ε₀ η, ∀ ξ ≥ a, -(C * ε ^ ν) ≤ d ε (t + ξ) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (h ε₀ he)
  filter_upwards [eventually_ge_atTop (T-a)] with t ht ε hε ξ hξ
  exact hT _ (by linarith only [ht,hξ]) ε hε

/-- Interpolation between adjacent fixed apertures. The number of
times to be maximized is finite, but may depend on the lower endpoint. -/
theorem lateLower_of_dyadic (hη : 0 < η) (hC : 0 ≤ C) (hν : 0 ≤ ν)
    (hm : ∀ t, AntitoneOn (fun ε => d ε t) (Ioc 0 η))
    (h : ∀ n : ℕ, ∀ᶠ t in atTop, -(C * (η * dyadic n) ^ ν) ≤ d (η * dyadic n) t) :
    LateLower d η (C * 2 ^ ν) ν := by
  let e (n : ℕ) := η * dyadic n
  have hp (n : ℕ) : 0 < e n := mul_pos hη (dyadic_pos n)
  have hu (n : ℕ) : e n ≤ η := mul_le_of_le_one_right hη.le (dyadic_one n)
  have hstep (n : ℕ) : e n = 2 * e (n+1) := by
    simp only [e,dyadic,pow_succ]
    ring
  have he (n : ℕ) : ∀ᶠ t in atTop, ∀ ε ∈ Icc (e n) η, -(C * 2 ^ ν * ε ^ ν) ≤ d ε t := by
    induction n with
    | zero =>
      filter_upwards [h 0] with t ht ε hε
      have heq : ε = η := le_antisymm hε.2 (by simpa [e,dyadic] using hε.1)
      subst ε
      simp only [dyadic,pow_zero,mul_one] at ht
      exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hC (Real.one_le_rpow (by norm_num) hν))
        (Real.rpow_nonneg hη.le _))) ht
    | succ n ih =>
      filter_upwards [ih,h n] with t ht ht' ε hε
      by_cases ha : e n ≤ ε
      · exact ht ε ⟨ha,hε.2⟩
      have hε' := (hp _).trans_le hε.1
      have hj := hm t (show ε ∈ Ioc 0 η from ⟨hε',hε.2⟩) ⟨hp n,hu n⟩ (le_of_not_ge ha)
      refine le_trans (neg_le_neg ?_) (ht'.trans hj)
      rw [mul_assoc C, ← Real.mul_rpow (by norm_num) hε'.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hp n).le
        ((hstep n).le.trans (mul_le_mul_of_nonneg_left hε.1 (by norm_num))) hν) hC
  intro ε₀ h₀
  have ht : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero] using dyadic_tendsto.const_mul η
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const h₀).exists
  filter_upwards [he n] with t ht ε hε
  exact ht ε ⟨hn.le.trans hε.1,hε.2⟩

/-- Along any late sequence with bounded deficit, at fixed aperture
and fixed relative length v, a subsequence has a comparison profile.
The lattice secants only need a one-sided lower transfer. -/
def Transfers (P : Costs) (α A B D : ℝ) (N : ℕ) (η : ℝ)
    (S : ℝ → ℝ → ℝ) (x : ℝ → ℝ) (L : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε ∈ Ioc 0 η, ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
    (∀ j, S ε (t j) - x (t j) ≤ 1) →
    ∃ (k : ℕ → ℕ) (F : ℝ → ℝ → ℝ) (i G : ℝ → ℝ),
      StrictMono k ∧ Comparison P α A B D N F i G ∧
      Tendsto (x ∘ t ∘ k) atTop (𝓝 (stripMean α i)) ∧
      ∀ v ∈ Ioo (0 : ℝ) 1, ∀ z < armMean α F v, ∀ᶠ j in atTop, z ≤ L v (t (k j))

variable {P : Costs} {α A B D δ K : ℝ} {N : ℕ} {S L : ℝ → ℝ → ℝ} {x : ℝ → ℝ}

private theorem fixed_lower (h : Transfers P α A B D N η S x L)
    (hε : ε ∈ Ioc 0 η) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1)
    (hF : ∀ F i G, Comparison P α A B D N F i G →
      stripMean α i - C * v ^ ν ≤ armMean α F v)
    (hL : ∀ t, S ε t - x t ≤ 1 → L v t - K * v ≤ S ε t)
    (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∀ᶠ t in atTop, -(C * v ^ ν + (K+1) * v) ≤ S ε t - x t := by
  by_contra hf
  have hb := frequently_atTop.mp (not_eventually.mp hf)
  choose t ht he using fun j : ℕ => hb j
  have ht' : Tendsto t atTop atTop := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  have hv' := hv.1
  have hs (j : ℕ) : S ε (t j) - x (t j) ≤ 1 :=
    ((not_le.mp (he j)).le.trans (neg_nonpos.mpr (by positivity))).trans zero_le_one
  obtain ⟨k,F,i,G,_,hc,hx,hl⟩ := h ε hε t ht' hs
  obtain ⟨j,hj,hj'⟩ := ((hl v hv _ (show armMean α F v - v/2 < armMean α F v by
    linarith only [hv'])).and (hx.eventually_lt_const
      (show stripMean α i < stripMean α i + v/2 by linarith only [hv']))).exists
  simp only [Function.comp_apply] at hj'
  apply he (k j)
  linarith only [hj,hj',hF F i G hc,hL (t (k j)) (hs (k j))]

/-- First inequality of the fixed-angle lift. The transfer is applied
at v = ε^(δ/2) before taking the finite maximum of the late times. -/
theorem Transfers.lower (h : Transfers P α A B D N η S x L)
    (hα : α < 1/4) (hA : 4 ≤ A) (hB : 0 ≤ B)
    (hη : 0 < η) (hη' : η < 1) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hm : ∀ t, AntitoneOn (fun ε => S ε t) (Ioc 0 η))
    (hL : ∀ ε ∈ Ioc 0 η, ∀ v ∈ Ioo (0 : ℝ) 1, ∀ t,
      S ε t - x t ≤ 1 → L v t - K * ε ^ δ / v ≤ S ε t) :
    ∃ ν C : ℝ, 0 < ν ∧ ν < 1/32 ∧ 0 < C ∧
      LateLower (fun ε t => S ε t - x t) η C ν := by
  obtain ⟨β,M,hβ,_,hM,hF⟩ := uniform_lower P N D hα hA hB
  let q := min (1/64 : ℝ) (min (δ/2) (δ/2*β))
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1/32 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨q,(M + (K+1)) * 2 ^ q,hq,hq',by positivity,?_⟩
  refine lateLower_of_dyadic hη (by positivity) hq.le
    (fun t _ ha _ hb hab => sub_le_sub (hm t ha hb hab) le_rfl) ?_
  intro n
  let ε := η * dyadic n
  have hε : ε ∈ Ioc 0 η := ⟨mul_pos hη (dyadic_pos n),mul_le_of_le_one_right hη.le (dyadic_one n)⟩
  let v := ε ^ (δ/2)
  have he := hε.2.trans_lt hη'
  have hv : v ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hε.1 _, Real.rpow_lt_one hε.1.le he (by positivity)⟩
  have hv' : ε ^ δ / v = v := by
    rw [div_eq_iff hv.1.ne', show δ = δ/2+δ/2 by ring, Real.rpow_add hε.1]
  have hl (t : ℝ) (ht : S ε t - x t ≤ 1) : L v t - K * v ≤ S ε t := by
    simpa only [mul_div_assoc, hv'] using hL ε hε v hv t ht
  filter_upwards [fixed_lower h hε hv (fun F i G hc => hF F i G hc v hv.1 hv.2)
    hl hM.le hK] with t ht
  refine le_trans (neg_le_neg ?_) ht
  rw [add_mul M (K+1), show v ^ β = ε ^ (δ/2*β) by rw [Real.rpow_mul hε.1.le]]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hε.1 he.le
      ((min_le_right _ _).trans (min_le_right _ _))) hM.le)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hε.1 he.le
      ((min_le_right _ _).trans (min_le_left _ _))) (by positivity))

end UniqueCFT.Selection.FiniteArm
end
