module

public import UniqueCFT.Lattice.Report.Stationary
public import UniqueCFT.Lattice.Report.Window
import Mathlib.Tactic.Linarith

/-! The physical single-cell log-ratio state. Translation reduces all
sites to the origin. Normalization recovers the probabilities from the
rooted function on tables, including at exceptional boundary records. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTModel.Ising3D
open scoped Classical Topology

namespace Law

variable {A : Type} [Fintype A] (p q : Law A) {m d : ℝ}

def logRatio (a b : A) := Real.log (p.mass b / p.mass a)

theorem logRatio_sub (a b : A) : p.logRatio a b = Real.log (p.mass b) - Real.log (p.mass a) :=
  Real.log_div (p.positive b).ne' (p.positive a).ne'

@[simp] theorem logRatio_self (a : A) : p.logRatio a a = 0 := by rw [logRatio_sub, sub_self]

theorem logRatio_recover (a b : A) :
    p.mass b = Real.exp (p.logRatio a b) / ∑ i, Real.exp (p.logRatio a i) := by
  have he (i : A) : Real.exp (p.logRatio a i) = p.mass i / p.mass a :=
    Real.exp_log (div_pos (p.positive _) (p.positive _))
  simp only [he, ← Finset.sum_div, p.total, div_div_div_cancel_right₀ (p.positive a).ne', div_one]

theorem logRatio_le (hm : 0 < m) (hp : ∀ i, m ≤ p.mass i) (a b : A) :
    |p.logRatio a b| ≤ -Real.log m := by
  rw [logRatio_sub]
  have hl (i) := Real.log_le_log hm (hp i)
  have hu (i) := Real.log_nonpos (p.positive i).le (p.le_one i)
  exact abs_le.mpr ⟨by linarith only [hl b,hu a], by linarith only [hl a,hu b]⟩

theorem logRatio_gap (hm : 0 < m) (hp : ∀ i, m ≤ p.mass i) (hq : ∀ i, m ≤ q.mass i)
    (hd : ∀ i, |p.mass i - q.mass i| ≤ d) (a b : A) :
    |p.logRatio a b - q.logRatio a b| ≤ 2 * (d/m) := by
  have hu (i : A) := log_gap_of_floor (p.positive i) hm (hq i) (hd i)
  have hl (i : A) := log_gap_of_floor (q.positive i) hm (hp i)
    ((abs_sub_comm _ _).trans_le (hd i))
  rw [logRatio_sub, logRatio_sub]
  exact abs_le.mpr ⟨by linarith only [hl b,hu a], by linarith only [hu b,hl a]⟩

theorem tendsto_of_logRatio {u : ℕ → Law A} (a : A)
    (h : ∀ b, ∃ c : ℝ, Tendsto (fun k => (u k).logRatio a b) atTop (𝓝 c)) (b : A) :
    ∃ c : ℝ, Tendsto (fun k => (u k).mass b) atTop (𝓝 c) := by
  choose c hc using h
  have hp : 0 < ∑ i, Real.exp (c i) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨a,Finset.mem_univ a⟩
  have ht (i) := (Real.continuous_exp.tendsto _).comp (hc i)
  refine ⟨_, ((ht b).div (tendsto_finsetSum Finset.univ fun i _ => ht i) hp.ne').congr
    fun k => ?_⟩
  exact ((u k).logRatio_recover a b).symm

end Law

namespace Allowed

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ} (W : Allowed P s) (a : P.menu.A)

/-- A rooted log-ratio, with the distinguished symbol read at the origin. -/
def q (x : Site → P.menu.A) := (W.conditional 0 x).logRatio a (x 0)

theorem q_zero {x : Site → P.menu.A} (h : x 0 = a) : W.q a x = 0 := by
  rw [q, h, Law.logRatio_self]

theorem q_le (x : Site → P.menu.A) : |W.q a x| ≤ -Real.log (P.menu.floor / 2) :=
  Law.logRatio_le _ (half_pos P.menu.pos) (W.conditional_lower 0 x) _ _

theorem q_variation {n : ℕ} {x y : Site → P.menu.A} (h : ∀ j ∈ around 0 n, x j = y j) :
    |W.q a x - W.q a y| ≤ 2 * (P.tail n / (P.menu.floor / 2)) := by
  have hx : x 0 = y 0 := h _ (mem_around.mpr (by
    rw [sub_self, ConstructiveQFT.Model.Ising3D.ScalingLimit.latticeRadius_eq_zero.mpr rfl]
    exact Nat.zero_le _))
  rw [q, q, hx]
  exact Law.logRatio_gap _ _ (half_pos P.menu.pos) (W.conditional_lower _ _)
    (W.conditional_lower _ _) (W.variation (n := n) (fun _ hj => h _ (Finset.mem_erase.mp hj).2)) _ _

def evaluation {A : Type} (i : Site) (x : Site → A) (b : A) : Site → A :=
  Function.update (fun j => x (j+i)) 0 b

theorem q_evaluation (i : Site) (x : Site → P.menu.A) (b : P.menu.A) :
    W.q a (evaluation i x b) = (W.conditional i x).logRatio a b := by
  rw [q, evaluation, W.conditional_update, Function.update_self, W.conditional_shift i]

theorem recover (i : Site) (x : Site → P.menu.A) (b : P.menu.A) :
    (W.conditional i x).mass b =
      Real.exp (W.q a (evaluation i x b)) / ∑ c, Real.exp (W.q a (evaluation i x c)) := by
  simp_rw [W.q_evaluation]
  exact (W.conditional i x).logRatio_recover a b

end Allowed
end UniqueCFT.Report
end
