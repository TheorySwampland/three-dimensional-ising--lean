module

public import UniqueCFT.Lattice.Report.LogRatio
import Mathlib.Tactic.Linarith

/-! Rooted log ratios control the speed of every finite conditional
table with a uniform factor two, independently of its size, probability
floor and location. Only finite perturbations of a constant exterior
are needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D
open Instrument (entry overwrite)
open scoped Topology Classical

namespace Law

variable {A : Type} [Fintype A] (p q : Law A) {a : A} {d : ℝ}

private theorem mass_sub_of_ratio_gap (h : ∀ b, dist (p.logRatio a b) (q.logRatio a b) ≤ d)
    (b : A) : p.mass b - q.mass b ≤ 2*d := by
  have hc : ∃ c, p.mass c ≤ q.mass c := by
    by_contra! hlt
    have ne := p.nonempty
    have hs := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun c _ => hlt c)
    rw [p.total,q.total] at hs
    exact lt_irrefl _ hs
  obtain ⟨c,hc⟩ := hc
  have hd := dist_nonneg.trans (h b)
  have hb := h b
  have hj := h c
  rw [Real.dist_eq,logRatio_sub,logRatio_sub] at hb hj
  have hu : Real.log (p.mass b) - Real.log (q.mass b) ≤ 2*d := by
    linarith only [(abs_le.mp hb).2,(abs_le.mp hj).1,Real.log_le_log (p.positive c) hc]
  have ht := Real.log_le_sub_one_of_pos (div_pos (q.positive b) (p.positive b))
  rw [Real.log_div (q.positive b).ne' (p.positive b).ne'] at ht
  have he := mul_le_mul_of_nonneg_right ht (p.positive b).le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ (p.positive b).ne',one_mul] at he
  refine le_trans ?_ (mul_le_of_le_one_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hd)
    (p.le_one b))
  linarith only [he,mul_le_mul_of_nonneg_right hu (p.positive b).le]

theorem mass_dist_of_ratio_gap (h : ∀ b, dist (p.logRatio a b) (q.logRatio a b) ≤ d)
    (b : A) : dist (p.mass b) (q.mass b) ≤ 2*d := by
  rw [Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨p.mass_sub_of_ratio_gap q h b,
    q.mass_sub_of_ratio_gap p (a := a) (fun c => (dist_comm _ _).trans_le (h c)) b⟩

end Law

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s t : ℕ}

namespace Allowed

def rooted (W : Allowed P s) (S : Finset Site) (a : P.menu.A)
    (z : Brook.Entry ↥S P.menu.A) : ℝ :=
  W.q a (evaluation z.1.val (overwrite S (fun _ => a) z.2.1) z.2.2)

theorem entry_lipschitz (W : Allowed P s) (U : Allowed P t) (S : Finset Site)
    (a : P.menu.A) :
    dist (entry W.conditional S (fun _ => a)) (entry U.conditional S (fun _ => a)) ≤
      2 * dist (W.rooted S a) (U.rooted S a) := by
  apply (dist_pi_le_iff (by positivity)).mpr
  rintro ⟨i,y,b⟩
  apply Law.mass_dist_of_ratio_gap _ _ (a := a)
  intro c
  have h := dist_le_pi_dist (W.rooted S a) (U.rooted S a) (i,y,c)
  simp only [rooted,q_evaluation] at h
  exact h

end Allowed

end UniqueCFT.Report
end
