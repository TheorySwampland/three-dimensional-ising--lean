module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform Taylor estimate along a family of segments. A bound on
the oscillation of the last derivative is sufficient, with no need to
choose a scalar supporting functional separately on each segment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Metric
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem taylor_segment {a : ℕ → ℝ → F} {b : F} {M : ℝ} (hM : 0 ≤ M) (n : ℕ)
    (hd : ∀ k < n, ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (a k) (a (k+1) t) t)
    (hz : ∀ k < n, a k 0 = 0)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ‖a n t-b‖ ≤ M) :
    ∀ t ∈ Icc (0:ℝ) 1, ‖a 0 t - (t^n/n.factorial) • b‖ ≤ M := by
  induction n generalizing a with
  | zero => simpa only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_smul]
  | succ n ih =>
    have he := ih (a := fun k => a (k+1)) (fun k hk => hd _ (Nat.succ_lt_succ hk))
      (fun k hk => hz _ (Nat.succ_lt_succ hk)) hb
    let u (s : ℝ) := a 0 s - (s^(n+1)/(n+1).factorial) • b
    let v (s : ℝ) := a 1 s - (s^n/n.factorial) • b
    have h₀ : u 0 = 0 := by simp [u,hz _ (Nat.succ_pos n)]
    have hu (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivWithinAt u (v s) (Icc 0 1) s := by
      have hd' : HasDerivAt (fun t : ℝ => t^(n+1)/(n+1).factorial) (s^n/n.factorial) s := by
        have h := (hasDerivAt_pow (n+1) s).div_const ((n+1).factorial : ℝ)
        rw [Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,
          mul_div_mul_left _ _ (by positivity)] at h
        rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
        simpa only [Nat.cast_add,Nat.cast_one] using h
      exact ((hd _ (Nat.succ_pos n) s hs).sub (hd'.smul_const b)).hasDerivWithinAt
    intro t ht
    have hr := norm_image_sub_le_of_norm_deriv_le_segment' hu
      (fun s hs => he _ (Ico_subset_Icc_self hs)) t ht
    rw [h₀,sub_zero,sub_zero] at hr
    exact hr.trans (mul_le_of_le_one_right hM ht.2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace F] {f : E → F} {P : E →L[ℝ] E}

def diagonal (f : E → F) (n : ℕ) (x u : E) :=
  iteratedFDeriv ℝ n f x (fun _ => u)

theorem diagonal_derivative (n : ℕ) {x u : E} {t : ℝ}
    (hf : AnalyticAt ℝ f (x+t • u)) :
    HasDerivAt (fun s : ℝ => diagonal f n (x+s • u) u)
      (diagonal f (n+1) (x+t • u) u) t := by
  have h : AnalyticOnNhd ℝ f {x+t • u} := by
    intro z hz
    rwa [mem_singleton_iff.mp hz]
  have hd := (h.iteratedFDeriv n _ (mem_singleton _)).differentiableAt
  have hl : HasDerivAt (fun s : ℝ => x+s • u) u t := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id t).smul_const u).const_add x
  exact (hd.hasFDerivAt.continuousMultilinear_apply_const
    (fun _ => u)).comp_hasDerivAt t hl

omit [CompleteSpace F] in
theorem diagonal_bound (n : ℕ) (f : E → F) (x u : E) :
    ‖diagonal f n x u‖ ≤ ‖iteratedFDeriv ℝ n f x‖ * ‖u‖^n := by
  simpa only [diagonal,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (iteratedFDeriv ℝ n f x).le_opNorm (fun _ => u)

theorem diagonal_approximation (n : ℕ) (hf : AnalyticAt ℝ f 0)
    (hz : ∀ᶠ x in 𝓝 (0:E), ∀ k < n, diagonal f k (x-P x) (P x) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 (0:E),
      ‖f x - (1/(n.factorial:ℝ)) • diagonal f n 0 (P x)‖ ≤ ε*‖P x‖^n := by
  have ha : AnalyticOnNhd ℝ f {(0:E)} := by
    intro z hz
    rwa [mem_singleton_iff.mp hz]
  have ht := (ha.iteratedFDeriv n _ (mem_singleton _)).continuousAt
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff_ball.mp
    (hf.eventually_analyticAt.and (ht.eventually (show ∀ᶠ z in 𝓝 (iteratedFDeriv ℝ n f 0),
      z ∈ ball (iteratedFDeriv ℝ n f 0) ε from ball_mem_nhds _ hε)))
  have hp : Tendsto (fun x : E => x-P x) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,map_zero,sub_zero] using
      (tendsto_id (x := 𝓝 (0:E))).sub (P.continuous.tendsto 0)
  have he : ∀ᶠ x in 𝓝 (0:E), x ∈ ball (0:E) r := ball_mem_nhds _ hr
  filter_upwards [hz,he,hp.eventually he] with x hx hx' hy
  let y := x-P x
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : y+t • P x ∈ ball (0:E) r := by
    have hb := (convex_ball (0:E) r).add_smul_sub_mem hy hx' ht
    rwa [sub_sub_cancel] at hb
  let a (k : ℕ) (t : ℝ) := diagonal f k (y+t • P x) (P x)
  have hb := taylor_segment (a := a) (b := diagonal f n 0 (P x))
    (show 0 ≤ ε*‖P x‖^n by positivity) n
    (fun k _ t ht => diagonal_derivative k (hu _ (hs t ht)).1)
    (fun k hk => by simpa only [a,y,zero_smul,add_zero] using hx k hk)
  have hc (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖a n t-diagonal f n 0 (P x)‖ ≤ ε*‖P x‖^n := by
    let L := iteratedFDeriv ℝ n f (y+t • P x)-iteratedFDeriv ℝ n f 0
    have hL : ‖L‖ ≤ ε := by
      simpa only [L,dist_eq_norm] using (mem_ball.mp (hu _ (hs t ht)).2).le
    have hl := L.le_opNorm (fun _ => P x)
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right hL (by positivity))
  have h := hb hc 1 (right_mem_Icc.mpr zero_le_one)
  simpa only [a,y,one_smul,sub_add_cancel,one_pow,diagonal,iteratedFDeriv_zero_apply] using h

end UniqueCFT.Rigidity
end
