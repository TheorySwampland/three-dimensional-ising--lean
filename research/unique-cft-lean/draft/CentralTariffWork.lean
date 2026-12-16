module

public import UniqueCFT.Analysis.Rigidity.Chain.TariffEdge
import Mathlib.Tactic.Ring

/-! The two endpoint corrections cancel at every interior vertex.
This gives a single derivative bound independent of the number of
short edges, without any regularity assumption on the velocity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Tariff

open Set Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {v : E → ℝ} {ω : Form E} {K c : ℝ} {U : E → E}
    {p : ℕ → E} {n : ℕ}

theorem work_derivative (hS : Convex ℝ S) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hd : ∀ x ∈ S, DifferentiableAt ℝ ω x)
    (ho : ∀ x ∈ S, ∀ y ∈ S, |v x-v y| ≤ K*‖y-x‖ ∧
      ‖fderiv ℝ ω x - fderiv ℝ ω y‖ ≤ K*(v x+v y+‖y-x‖))
    (hs : ∀ x ∈ S, ∀ u t, |fderiv ℝ ω x u t - fderiv ℝ ω x t u| ≤
      2*(K*v x)*‖u‖*‖t‖)
    (hp : ∀ i ≤ n, p i ∈ S)
    (hshort : ∀ i < n, short v c (p i) (p (i+1)))
    (hu : ∀ i ≤ n, ‖U (p i)‖ ≤ 1) :
    ∃ a, HasDerivAt (fun t : ℝ => work ω (fun i => p i - t • U (p i)) n) a 0 ∧
      |a - ω (p 0) (U (p 0)) + ω (p n) (U (p n))| ≤
        K*(4+(K+1)*c)*∑ i ∈ range n, (v (p i)+v (p (i+1)))*‖p (i+1)-p i‖ := by
  induction n with
  | zero =>
    refine ⟨0,?_,by simp⟩
    simpa only [work,range_zero,sum_empty] using hasDerivAt_const (0:ℝ) (0:ℝ)
  | succ n ih =>
    have hn := Nat.le_succ n
    obtain ⟨a,ha,h₁⟩ := ih (fun i hi => hp i (hi.trans hn))
      (fun i hi => hshort i (hi.trans_le hn)) (fun i hi => hu i (hi.trans hn))
    obtain ⟨b,hb,h₂⟩ := edge_derivative hS hK hc hd ho hs
      (hp n hn) (hp _ le_rfl) (hshort _ (Nat.lt_succ_self n)) (hu n hn) (hu _ le_rfl)
    refine ⟨a+b,?_,?_⟩
    · simpa only [work,sum_range_succ,Pi.add_apply] using ha.add hb
    rw [sum_range_succ,mul_add,show a+b - ω (p 0) (U (p 0)) + ω (p (n+1)) (U (p (n+1))) =
      (a - ω (p 0) (U (p 0)) + ω (p n) (U (p n))) +
      (b - ω (p n) (U (p n)) + ω (p (n+1)) (U (p (n+1)))) by ring]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

end UniqueCFT.Rigidity.Chain.Tariff
end
