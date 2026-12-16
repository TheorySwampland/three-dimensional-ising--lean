module

public import UniqueCFT.Model.Report.TrialLimit
public import UniqueCFT.Lattice.Report.Polymer.RealLog
import Mathlib.Tactic.Positivity

/-! Real logarithmic trial estimates follow from complex likelihood
ratios on the common polymer ball. Positivity is required only at the
center. The same smaller ball works for every finite step. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer.RealSpace

open QFTModel.Ising3D Filter Set Metric
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Radial.Weight} {a : P.menu.A} {r s t M m C B δ : ℝ}
    [Fact (1 < r)] [Fact (1 < s)]

theorem fit_ratios (D : Radial.Step P n w a) (hr : w.value < r) (hs : r < s) (ht : s < t)
    (x : RealSpace P.menu.A r) (N : ℕ → Space P.menu.A r → (Site → P.menu.A) → ℂ)
    (hδ : 0 < δ) (hm : 0 < m) (hM : 0 < M) (_hC : 0 < C)
    (ho : ∀ j b, AnalyticOnNhd ℂ (fun z => N j z b) (ball (embed x) δ))
    (hb : ∀ j, ∀ z ∈ ball (embed x) δ, Controlled radius (N j z) M)
    (hx : ∀ j b, m ≤ (N j (embed x) b).re)
    (hc : ∀ f : (Site → P.menu.A) → ℂ, Controlled radius f M → (∀ b, m/2 ≤ (f b).re) →
      Controlled t (fun b => Complex.log (f b)) B)
    (he : ∀ᶠ j in atTop, ∀ y ∈ ball x δ, ∀ b,
      ‖N j (embed y) b - Complex.exp (D.trial (8*j) b (embedding a w hr y) : ℂ)‖ ≤
        C * (1/radius)^(8*j)) :
    ∃ Q δ' C' τ, Fit D hr hs x Q δ' C' τ := by
  obtain ⟨η,hη,hηδ,Q,ha,hq,hu⟩ := pack_ratios hs ht x N hδ hm hM ho hb hx hc
  have hp := zero_lt_one.trans radius_gt
  let τ := (1/radius)^8
  have hτ : 0 ≤ τ := pow_nonneg (by positivity) _
  have hτ' : τ < 1 := pow_lt_one₀ (by positivity) ((div_lt_one hp).mpr
    (by exact radius_gt)) (by decide : (8:ℕ) ≠ 0)
  let C' := max B (C/(m/4))
  refine ⟨Q,η,C',τ,hη,hτ,hτ',ha,fun j z hz => (hq j z hz).trans (le_max_left _ _),?_⟩
  have hn := (tendsto_pow_atTop_nhds_zero_of_lt_one hτ hτ').const_mul C
  rw [mul_zero] at hn
  filter_upwards [he,hn.eventually_le_const (show 0 < m/4 by positivity)] with j hj hε
  intro y hy b
  obtain ⟨hl,hrd⟩ := hu j y hy b
  have hd := hj y (ball_subset_ball hηδ hy) b
  rw [pow_mul] at hd
  rw [radial_read,hrd]
  have hv := real_log_bound hm hl hd hε
  refine hv.trans ?_
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hτ _)

end UniqueCFT.Report.Polymer.RealSpace
end
