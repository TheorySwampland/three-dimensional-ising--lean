module

public import UniqueCFT.Model.Report.TrialWeight
public import UniqueCFT.Model.Report.TrialPartition
public import UniqueCFT.Model.Report.TrialLimit
public import UniqueCFT.Analysis.Normal.TraceJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The untruncated analytic input directions can be tested in each
finite log partition. Normalizing each partition at the central field
gives a common bound for all complex increments in a shrinking ball. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer.RealSpace

open Filter Set Metric QFTModel.Ising3D NormalFamily Speed
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Radial.Weight} {a : P.menu.A} {D : Radial.Step P n w a}
    {r s C δ τ : ℝ} [Fact (1 < r)] [Fact (1 < s)]
    {x : RealSpace P.menu.A r} {Q : ℕ → Space P.menu.A r → Space P.menu.A s}

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

theorem partition_trace (hr : w.value < r) (D : Radial.Step P n w a)
    (x : RealSpace P.menu.A r) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∀ᶠ j : ℕ in atTop, ∀ b : Site → P.menu.A, ∃ F : Space P.menu.A r → ℂ,
      NormalFamily.Trace embed x (fun y => D.logPartition (8*j) b (embedding a w hr y) -
        D.logPartition (8*j) b (embedding a w hr x)) F (ρ^j) logCap := by
  obtain ⟨d,hd,B,hB,h⟩ := trial_weight hr D x
  have ht := (cost_limit hρ hρ').const_mul B
  rw [mul_zero] at ht
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ').eventually_le_const hd,
    ht.eventually_le_const (show (0:ℝ) < 1/4 by norm_num)] with j hj hk b
  choose F ha he hv using h j b
  let g := fun z => D.logWeight (8*j) b z (embedding a w hr x)
  let _ : Nonempty P.menu.A := ⟨a⟩
  have hs (u) (hu : u ∈ ball (embed x) (ρ^j)) (z) : ‖F z u - g z‖ ≤ 1/4 := by
    have h₁ : (j+2:ℝ)^3 ≤ (8*(j:ℝ)+2)^6 := by
      have h' : (j:ℝ)+2 ≤ 8*(j:ℝ)+2 := by linarith only [Nat.cast_nonneg (α := ℝ) j]
      exact (pow_le_pow_left₀ (by positivity) h' 3).trans (pow_le_pow_right₀
        (by linarith only [Nat.cast_nonneg (α := ℝ) j]) (by decide))
    change ‖F z u - (D.logWeight (8*j) b z (embedding a w hr x) : ℂ)‖ ≤ _
    rw [← he z x (mem_ball_self hd)]
    refine (hv z u (ball_subset_ball hj hu)).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul h₁ (mem_ball.mp hu).le dist_nonneg (by positivity)) hB.le).trans hk
  refine ⟨fun u => Complex.log (tilt g fun z => F z u),
    log_tilt_analytic g F (fun z => (ha z).mono (ball_subset_ball hj)) hs,
    fun u hu => (log_tilt_bound g _ (hs u hu)).2,?_⟩
  intro y hy
  simp only [fun z => he z y (ball_subset_ball hj hy)]
  exact log_tilt_real g (fun z => D.logWeight (8*j) b z (embedding a w hr y))

namespace Fit

variable {hr : w.value < r} {hs : r < s} (h : Fit D hr hs x Q δ C τ)

include h

theorem trial_value_bound :
    ∀ᶠ j in atTop, ∀ b, |D.trial (8*j) b (embedding a w hr x)| ≤ 2*C := by
  have hx := mem_ball_self (x := x) h.radius
  have hc : 0 ≤ C := (norm_nonneg _).trans (h.bound 0 _ (mem_ball_self h.radius))
  filter_upwards [h.error] with j hj b
  have he := hj x hx b
  rw [radial_read] at he
  have hb : |read r b (trial hs.le (Q j) x)| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact (read_le _ _).trans ((norm_re_le _).trans ((Space.norm_restrict _ _).trans
      (h.bound j _ (mem_ball_self h.radius))))
  have hd := mul_le_of_le_one_right hc (pow_le_one₀ h.nonneg h.lt.le (n := j))
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp hb).1,(abs_le.mp hb).2,hd]

theorem physical_trace (b : Site → P.menu.A) :
    Traced embed x (fun j => D.trial (8*j) b ∘ embedding a w hr) := by
  intro ρ hρ hρ'
  have ht := compare_exp hρ.le hρ' (2*C+logCap+logCap)
  filter_upwards [partition_trace hr D x hρ hρ',h.trial_value_bound,ht] with j hj hb hh
  obtain ⟨F,hF⟩ := hj (Function.update b 0 (b 0))
  obtain ⟨G,hG⟩ := hj (Function.update b 0 a)
  let c := D.trial (8*j) b (embedding a w hr x)
  refine ⟨fun z => (c:ℂ)+F z-G z,
    fun z hz => (analyticAt_const.add (hF.analytic z hz)).sub (hG.analytic z hz),?_,?_⟩
  · intro z hz
    have h₁ : ‖(c:ℂ)‖ ≤ 2*C := by rw [Complex.norm_real,Real.norm_eq_abs]; exact hb b
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add h₁ (hF.bound _ hz))) (hG.bound _ hz)).trans ?_)
    rw [one_pow] at hh
    rw [← one_div,le_div_iff₀ (pow_pos hρ j)]
    exact hh.le
  intro y hy
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,hF.value _ hy,hG.value _ hy,
    c,Function.comp_apply,Radial.Step.trial]
  ring

end Fit
end UniqueCFT.Report.Polymer.RealSpace
end
