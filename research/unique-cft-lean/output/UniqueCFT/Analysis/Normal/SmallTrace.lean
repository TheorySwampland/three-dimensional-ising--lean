module

public import UniqueCFT.Analysis.Normal.Trace
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A holomorphic bound on every exponentially shrinking ball
is preserved by differentiation. An exponentially small real part
therefore has exponentially small real derivatives of each fixed order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.NormalFamily

open Filter Set Metric
open scoped Topology Classical

theorem compare_exp {u v : ℝ} (hu : 0 ≤ u) (h : u < v) (C : ℝ) :
    ∀ᶠ j : ℕ in atTop, C*u^j < v^j := by
  have hv := hu.trans_lt h
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hu hv.le)
    ((div_lt_one hv).mpr h)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const zero_lt_one] with j hj
  rwa [div_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos hv j),one_mul] at hj

private theorem choose_radius {u v z : ℝ} (hu : u < 1) (hz : z < v) :
    ∃ t : ℝ, u < t ∧ t < 1 ∧ z < v*t^3 ∧ u < t^2 := by
  have h₁ : Continuous (fun t => v*(t:ℝ)^3) := by fun_prop
  have h₂ : Continuous (fun t => (t:ℝ)^2) := by fun_prop
  have ha : z < v*(1:ℝ)^3 := by simpa using hz
  have hb : u < (1:ℝ)^2 := by simpa using hu
  obtain ⟨t,ht,hl,h₁',h₂'⟩ := ((show ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds ((lt_mem_nhds hu).and
      (((h₁.tendsto 1).eventually (lt_mem_nhds ha)).and
        ((h₂.tendsto 1).eventually (lt_mem_nhds hb)))))).exists
  exact ⟨t,hl,ht,h₁',h₂'⟩

variable {X E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]

def Traced (L : X →L[ℝ] E) (x : X) (f : ℕ → X → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ j : ℕ in atTop, ∃ F : E → ℂ, Trace L x (f j) F (r^j) (r^j)⁻¹

def SmallTrace (x : X) (f : ℕ → X → ℝ) : Prop :=
  ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∀ r : ℝ, 0 < r → r < 1 →
    ∀ᶠ j : ℕ in atTop, ∀ y ∈ ball x (r^j), |f j y| ≤ τ^j

variable {L : X →L[ℝ] E} {x : X} {f : ℕ → X → ℝ}

theorem Traced.derivative (h : Traced L x f) (hi : ∀ z, ‖L z‖ = ‖z‖) (v : X) :
    Traced L x (fun j => Trace.direction (f j) v) := by
  intro r hr hr'
  obtain ⟨t,ht,ht',_,hs⟩ := choose_radius hr' neg_one_lt_zero
  have hp := hr.trans ht
  filter_upwards [h _ hp ht',compare_exp hr.le ht 2,compare_exp hr.le hs (4*‖v‖)]
    with j hj h₁ h₂
  obtain ⟨F,hF⟩ := hj
  refine ⟨_,(hF.differentiate hi (pow_pos hp j) v).mono (by linarith only [h₁]) ?_⟩
  rw [← pow_mul,mul_comm 2 j,pow_mul] at h₂
  have htp := pow_pos hp j
  have hrp := pow_pos hr j
  field_simp
  linarith only [h₂]

private theorem loss {a b c t q d : ℝ} (ht : 0 < t)
    (h₁ : |a-b-t*d| ≤ c) (h₂ : |a| ≤ q) (h₃ : |b| ≤ q)
    {u : ℝ} (h₄ : 4*q ≤ t*u) (h₅ : 2*c ≤ t*u) : |d| ≤ u := by
  apply le_of_mul_le_mul_left _ ht
  rw [← abs_of_pos ht,← abs_mul,abs_of_pos ht,abs_le]
  rw [abs_le] at h₁ h₂ h₃
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄,h₅]

theorem SmallTrace.derivative (h : SmallTrace x f) (hc : Traced L x f)
    (hi : ∀ z, ‖L z‖ = ‖z‖) (v : X) :
    SmallTrace x (fun j => Trace.direction (f j) v) := by
  obtain ⟨τ,hτ,hτ',he⟩ := h
  obtain ⟨a,ha,ha'⟩ := exists_between hτ'
  have hap := hτ.trans ha
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt ha' ((div_lt_one hap).mpr ha))
  obtain ⟨hab,hτb⟩ := max_lt_iff.mp hb
  have hbp := hap.trans hab
  refine ⟨b,hbp,hb',?_⟩
  intro r hr hr'
  obtain ⟨s,hs,hs',has,_⟩ := choose_radius (max_lt hr' ha') hab
  obtain ⟨hrs,has'⟩ := max_lt_iff.mp hs
  have hsp := hr.trans hrs
  filter_upwards [hc _ hsp hs',he _ hsp hs',compare_exp hr.le hrs 2,
    compare_exp hap.le has' (2*‖v‖),compare_exp hτ.le ((div_lt_iff₀' hap).mp hτb) 4,
    compare_exp hap.le has (32*‖v‖^2)] with j hj hj' h₁ h₂ h₃ h₄ y hy
  obtain ⟨F,hF⟩ := hj
  have hY : y ∈ ball x (s^j/2) := ball_subset_ball (by linarith only [h₁]) hy
  have hV : a^j*‖v‖ < s^j/2 := by linarith only [h₂]
  have hZ : y+a^j • v ∈ ball x (s^j) := by
    have hD : dist (y+a^j • v) y < s^j/2 := by
      rwa [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hap j)]
    exact mem_ball.mpr ((dist_triangle _ _ _).trans_lt
      ((add_lt_add hD (mem_ball.mp hY)).trans_eq (add_halves _)))
  have hsj := pow_pos hsp j
  have haj := pow_pos hap j
  refine loss haj (hF.difference hi hsj hY v hV haj) (hj' _ hZ)
    (hj' _ (ball_subset_ball (half_le_self hsj.le) hY)) ?_ ?_
  · rw [← mul_pow]; exact h₃.le
  rw [mul_pow,← pow_mul,mul_comm 3 j,pow_mul] at h₄
  field_simp
  linarith only [h₄]

end UniqueCFT.NormalFamily
end
