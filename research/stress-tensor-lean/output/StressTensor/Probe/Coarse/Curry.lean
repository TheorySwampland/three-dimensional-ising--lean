module

public import StressTensor.Probe.Coarse.Main
public import StressTensor.Unit.Ratio.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The iterated limit is independent of the cutoff exponent and its
positive coefficient. We first compare to a power width whose cutoff
exponent is smaller than both prescribed exponents. -/

@[expose] public section
noncomputable section
namespace StressTensor.Probe.Coarse

open Filter StressTensor.Affine
open scoped Topology

variable {X : ℝ → ℕ → ℝ → ℝ} {ω₀ ω η κ L c : ℝ}
    {F : ℝ → ℝ} {T : ℝ → ℝ → ℕ} {M : ℝ → ℝ}

theorem lower_exponent (hl : CoarseLimit X ω₀ L) (he : ω ≤ ω₀) :
    CoarseLimit X ω L := by
  intro ε hε b hb
  obtain ⟨α,hα,M,t,hw⟩ := hl ε hε (min b 1) (lt_min hb one_pos)
  refine ⟨α,hα,M,t,?_⟩
  filter_upwards [hw, eventually_gt_atTop 0] with R hr hR
  obtain ⟨ho,ha,hb',hm,hfit,hx⟩ := hr
  have hp : (0:ℝ) < t R := by exact_mod_cast ho.pos
  have hu : 1 ≤ R / (t R : ℝ) :=
    (one_le_div hp).mpr ((div_le_one hR).mp (hb'.trans (min_le_right _ _)))
  exact ⟨ho,ha,hb'.trans (min_le_left _ _),
    (Real.rpow_le_rpow_of_exponent_le hu he).trans hm,hfit,hx⟩

theorem cutoff_fits (hω : ω₀ < ω) (hu : ω < 1) (hc : 0 < c) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, a ^ (-ω₀) < c * a ^ (-ω) ∧ a * (c * a ^ (-ω)) < 1/16 := by
  have hs := (Unit.Ratio.small_power (sub_pos.mpr hu)).const_mul c
  rw [mul_zero] at hs
  filter_upwards [self_mem_nhdsWithin,
    (Unit.Ratio.small_power (sub_pos.mpr hω)).eventually_lt_const hc,
    hs.eventually_lt_const (by norm_num : (0:ℝ)<1/16)] with a ha h1 h2
  have hp : 0 < a := ha
  constructor
  · have hh := mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hp (-ω))
    rwa [← Real.rpow_add hp, show ω - ω₀ + -ω = -ω₀ by ring] at hh
  rw [mul_left_comm, ← Real.rpow_one a]
  simpa only [Real.rpow_one, sub_eq_add_neg, Real.rpow_add hp] using h2

/-- Common limit at all fixed odd-width rules satisfying the ratio
condition, with the cutoff chosen independently of the lattice radius. -/
theorem curry_of_cutoff (hl : CoarseLimit X ω L) (hω : 0 < ω) (hu : ω < 1)
    (hx : WindowComparison X η κ) (hη : 0 < η) (hκ : 0 < κ)
    (ht : ∀ᶠ a : ℝ in 𝓝[>] 0, (∀ᶠ R : ℝ in atTop, Odd (T a R)) ∧
      Tendsto (fun R => (T a R : ℝ) / R) atTop (𝓝 a))
    (hm : ∀ᶠ a : ℝ in 𝓝[>] 0, a^(-ω) < M a ∧ a * M a < 1/16) :
    Tendsto (fun z : ℝ × ℝ => X z.2 (T z.1 z.2) (M z.1)) ((𝓝[>] 0).curry atTop) (𝓝 L) := by
  obtain ⟨l,δ,τ,hreg,hτ⟩ := regime hω hu hκ
  have hy := window_limit hreg hx hη hκ hτ hl
  obtain ⟨C,D,b,_,_,hb,he⟩ := window_to_coarse hreg hx hη hκ hτ
  have hz := (Unit.Ratio.small_power hη).const_mul C
  rw [mul_zero] at hz
  have hsmall : ∀ᶠ a : ℝ in 𝓝[>] 0, a < b :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hb)
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_curry_iff.mpr ?_
  filter_upwards [self_mem_nhdsWithin,hsmall,ht,hm,hz.eventually_lt_const (half_pos hε)]
    with a ha hab ht' hm' hC
  have hp : 0 < a := ha
  have hE := ((ht'.2.rpow_const (Or.inr hη.le)).const_mul C).add
    ((tendsto_rpow_neg_atTop hreg.power).const_mul D)
  rw [mul_zero,add_zero] at hE
  filter_upwards [ht'.1, fixed_bounds hp hab ht'.2 hm'.1 hm'.2, he (a/2) (half_pos hp),
    hE.eventually_lt_const hC, Metric.tendsto_nhds.mp hy _ (half_pos hε)]
    with R ho hR hR' hE' hL
  have hi := hR' (T a R) (M a) ho hR.1 hR.2.1 hR.2.2.1 hR.2.2.2
  rw [← Real.dist_eq] at hi
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add (hi.trans_lt hE') hL).trans_eq (add_halves ε))

theorem curry_multiple (hl : CoarseLimit X ω₀ L) (hw : 0 < ω₀)
    (hx : WindowComparison X η κ) (hη : 0 < η) (hκ : 0 < κ)
    (hω : 0 < ω) (hu : ω < 1) (hc : 0 < c)
    (ht : ∀ᶠ a : ℝ in 𝓝[>] 0, (∀ᶠ R : ℝ in atTop, Odd (T a R)) ∧
      Tendsto (fun R => (T a R : ℝ) / R) atTop (𝓝 a)) :
    Tendsto (fun z : ℝ × ℝ => X z.2 (T z.1 z.2) (c * z.1^(-ω)))
      ((𝓝[>] 0).curry atTop) (𝓝 L) := by
  have hp := lt_min hw hω
  have hsmall := (half_lt_self hp).trans_le (min_le_right _ _)
  exact curry_of_cutoff (M := fun a => c * a^(-ω))
    (lower_exponent hl ((half_lt_self hp).le.trans (min_le_left _ _)))
    (half_pos hp) (hsmall.trans hu) hx hη hκ ht (cutoff_fits hsmall hu hc)

theorem odd_ratio : ∀ᶠ a in 𝓝[>] (0:ℝ),
    (∀ᶠ R : ℝ in atTop, Odd (Unit.oddWidth (a * R))) ∧
      Tendsto (fun R => (Unit.oddWidth (a * R) : ℝ) / R) atTop (𝓝 a) := by
  filter_upwards [self_mem_nhdsWithin] with a ha
  refine ⟨Eventually.of_forall fun _ => Unit.oddWidth_odd _, ?_⟩
  simpa only [width, Nat.cast_one, div_one, one_mul] using
    width_ratio (q := 1) odd_one (show 0 < a from ha)

theorem curry_limit (hl : CoarseLimit X ω₀ L) (hw : 0 < ω₀)
    (hx : WindowComparison X η κ) (hη : 0 < η) (hκ : 0 < κ)
    (hω : 0 < ω) (hu : ω < 1) (hc : 0 < c) :
    Tendsto (fun z : ℝ × ℝ => X z.2 (Unit.oddWidth (z.1*z.2)) (c * z.1^(-ω)))
      ((𝓝[>] 0).curry atTop) (𝓝 L) :=
  curry_multiple (T := fun a R => Unit.oddWidth (a*R)) hl hw hx hη hκ hω hu hc odd_ratio

theorem coarse_of_curry (hu : ω < 1)
    (ht : Tendsto (fun z : ℝ × ℝ => X z.2 (Unit.oddWidth (z.1*z.2)) (2 * z.1^(-ω)))
      ((𝓝[>] 0).curry atTop) (𝓝 L)) :
    CoarseLimit X ω L := by
  intro ε hε b hb
  have hp : ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a := self_mem_nhdsWithin
  have hsmall : ∀ᶠ a : ℝ in 𝓝[>] 0, a < b :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hb)
  obtain ⟨a,ha,hab,hfit,⟨ho,hr⟩,he⟩ := (hp.and (hsmall.and
    (((cutoff_small hu).eventually_lt_const (by norm_num : (0:ℝ)<1/16)).and
      (odd_ratio.and (eventually_curry_iff.mp (Metric.tendsto_nhds.mp ht ε hε)))))).exists
  refine ⟨a/2,half_pos ha,cutoff ω a,fun R => Unit.oddWidth (a*R),?_⟩
  filter_upwards [ho,fixed_bounds ha hab hr (cutoff_gt ω ha) hfit,he] with R hR hb' he'
  exact ⟨hR,hb'.1,hb'.2.1,hb'.2.2.1,hb'.2.2.2,(Real.dist_eq _ _).symm.le.trans he'.le⟩

theorem change_exponent (hl : CoarseLimit X ω₀ L) (hw : 0 < ω₀)
    (hx : WindowComparison X η κ) (hη : 0 < η) (hκ : 0 < κ)
    (hω : 0 < ω) (hu : ω < 1) : CoarseLimit X ω L :=
  coarse_of_curry hu (curry_limit hl hw hx hη hκ hω hu zero_lt_two)

end StressTensor.Probe.Coarse
end
