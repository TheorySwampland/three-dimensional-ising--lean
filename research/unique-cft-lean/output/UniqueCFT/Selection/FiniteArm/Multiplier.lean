module

public import UniqueCFT.Selection.FiniteArm.Local

/-!
# Choosing a common first radius

At almost every logarithmic radius the whole sequence of annuli has
an affordable starting multiplier. A prescribed null set of multipliers
can be discarded at this step, including countably many exceptions.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology

variable {F : ℝ → ℝ → ℝ} {α γ B a b : ℝ}

/-- One choice of multiplier applies to the entire infinite sequence
of physical costs, including its vanishing tails. -/
def GoodMultiplier (F : ℝ → ℝ → ℝ) (a b s x : ℝ) : Prop :=
  let f := fun j : ℕ => F (4^j*x*exp s) (b*2^j*exp s)
  x ∈ Ioo a b ∧ Summable f ∧ (∑' j, f j) ≤ localCost F a b s / (b-a) ∧
    Tendsto (fun n => ∑' j, f (j+n)) atTop (𝓝 0)

theorem Growth.choose_multiplier (h : Growth α γ B F) (hγ : 2*α < 1-γ)
    (ha : 0 < a) (hab : a < b) :
    ∀ᵐ s, ∀ P : ℝ → Prop, (∀ᵐ x ∂volume.restrict (Ioc a b), P x) →
      ∃ x, P x ∧ GoodMultiplier F a b s x := by
  let μ := volume.restrict (Ioc a b)
  have hi : ∀ᵐ s, ∀ j, Integrable (fun x => FiniteArm.annulus F b j x s) μ := by
    apply ae_all_iff.mpr
    intro j
    have hi := (Budget.interval hab.le (annulus_measurable h b j)
      (fun _ hx => h.annulus hγ ha hx j)).1
    filter_upwards [hi.prod_left_ae] with s hs
    have hk : 0 < timeKernel α s := mul_pos (half_pos h.positive) (exp_pos _)
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hk.ne') _).mp hs
  filter_upwards [hi,(h.local_budget hγ ha hab.le).1] with s hs hsum P hP
  let f := fun j x => FiniteArm.annulus F b j x s
  have hm (j) : Measurable (f j) :=
    (annulus_measurable h b j).comp (measurable_id.prodMk measurable_const)
  have hp (j) : ∀ᵐ x ∂μ, 0 ≤ f j x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (h.annulus hγ ha ⟨hx.1.le,hx.2⟩ j).nonneg s
  have he (j) : (∫ x, f j x ∂μ) ≤ localTerm F a b j s := by
    simp only [localTerm_eq F ha hab.le,intervalIntegral.integral_of_le hab.le,μ,f,le_refl]
  obtain ⟨hfin,hint,hupper⟩ := integrate_series_ae hm hs hp he hsum.hasSum
  have ho : ∀ᵐ x ∂μ, x ∈ Ioo a b := by
    rw [show μ = volume.restrict (Ioo a b) from
      (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm]
    exact ae_restrict_mem measurableSet_Ioo
  have hdiff := sub_pos.mpr hab
  by_contra hn
  have hl : ∀ᵐ x ∂μ, localCost F a b s / (b-a) ≤ ∑' j, f j x := by
    filter_upwards [ho,hP,hfin] with x hx hg hf
    refine le_of_not_ge fun hu => hn ⟨x,hg,hx,?_⟩
    have he : (fun j => F (4^j*x*exp s) (b*2^j*exp s)) = (fun j => f j x) :=
      funext fun j => (annulus_eq F b j (ha.trans hx.1) s).symm
    rw [he]
    exact ⟨hf,hu,tendsto_sum_nat_add (fun j => f j x)⟩
  have hc := (integral_mono_ae (integrable_const _) hint hl).trans hupper
  rw [integral_const,show μ.real univ = b-a by
    simp only [μ,measureReal_restrict_apply_univ,Real.volume_real_Ioc,
      max_eq_left hdiff.le],smul_eq_mul,mul_div_cancel₀ _ hdiff.ne',localCost] at hc
  exact (lt_add_of_pos_left _ zero_lt_one).not_ge hc

end UniqueCFT.Selection.FiniteArm
end
