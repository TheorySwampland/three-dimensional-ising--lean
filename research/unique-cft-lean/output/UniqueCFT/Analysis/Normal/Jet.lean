module

public import UniqueCFT.Analysis.Normal.Bound
public import UniqueCFT.Analysis.Normal.Limit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Convergence at each tuple of directions of every order. A
multilinear derivative evaluated at a fixed tuple again takes values
in the original target space. This avoids any assumption of operator
norm convergence on infinite-dimensional balls. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.NormalFamily

open Set Filter Metric
open scoped Topology

variable {J E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {M : ℝ} {f : E → F} {V : Set E}
    {l : Filter J} [l.NeBot] {Q : J → E → F}

theorem jet_limit (ho : IsOpen V) (hd : ∀ j, AnalyticOnNhd ℂ (Q j) V)
    (hb : ∀ j, ∀ z ∈ V, ‖Q j z‖ ≤ M)
    (hf : ∀ z ∈ V, Tendsto (fun j => Q j z) l (𝓝 (f z))) (n : ℕ) :
    ∀ x ∈ V, ∀ v : Fin n → E,
      ∃ b, Tendsto (fun j => iteratedFDeriv ℂ n (Q j) x v) l (𝓝 b) := by
  induction n with
  | zero => exact fun x hx _ => ⟨_,hf x hx⟩
  | succ n ih =>
    intro x hx v
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho x hx
    let a := r / (2*(n+1:ℝ))
    have ha : 0 < a := by unfold a; positivity
    have hc : (n:ℝ)*a ≤ r/2 := by
      rw [← show (n+1:ℝ)*a = r/2 by unfold a; field_simp]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ha.le
    let H (j : J) (z : E) := iteratedFDeriv ℂ n (Q j) z (Fin.tail v)
    have hu : ball x (r/2) ⊆ V := (ball_subset_ball (half_le_self hr.le)).trans hs
    have hj (j : J) : DifferentiableOn ℂ (H j) (ball x (r/2)) := by
      intro z hz
      exact (((hd j).iteratedFDeriv n) _ (hu hz)).differentiableAt.differentiableWithinAt
        |>.continuousMultilinear_apply_const _
    have hh (j : J) (z) (hz : z ∈ ball x (r/2)) :
        ‖H j z‖ ≤ ((2/a)^n*M) * ∏ i, ‖Fin.tail v i‖ := by
      have he : dist z x + (n:ℝ)*a < r := by linarith only [mem_ball.mp hz,hc]
      exact (iteratedFDeriv ℂ n (Q j) z).le_of_opNorm_le
        (iterated_bound ((hd j).mono hs) (fun _ h => hb j _ (hs h)) ha n he) _
    have ht (y) (hy : y ∈ ball x (r/2)) :
        Tendsto (fun j => H j y) l (𝓝 (limUnder l fun j => H j y)) :=
      tendsto_nhds_limUnder (ih y (hu hy) _)
    obtain ⟨b,hb'⟩ := cauchy_map_iff_exists_tendsto.mp
      (derivative_cauchy (half_pos hr) hj hh ht (v 0))
    exact ⟨b,hb'.congr fun j =>
      ((((hd j).iteratedFDeriv n) _ hx).differentiableAt.iteratedFDeriv_succ_apply_left'
        (m := v)).symm⟩

end UniqueCFT.NormalFamily
end
