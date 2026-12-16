module

public import UniqueCFT.Conformal.Domain.Resolution
public import UniqueCFT.Conformal.Modular.Tomita
public import UniqueCFT.Analysis.Modular.Limit.Truncate

/-! Polynomial decay of arbitrary order in the dyadic modular
cutoffs. Applying the skew generator loses exactly one power of
the cutoff frequency. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Resolution

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {M : ModularAction E} {P : Resolution M} {x : E} {A : ℝ} {m : ℕ}

def order (m : ℕ) : ℕ := 4*m+5

def rate (m : ℕ) : ℝ := (1/2 : ℝ) ^ order m

theorem rate_pos (m : ℕ) : 0 < rate m := by unfold rate; positivity

theorem rate_bound (m : ℕ) : rate m ≤ 1/32 :=
  (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (show 5 ≤ order m by unfold order; omega)).trans_eq (by norm_num)

theorem rate_succ (m : ℕ) : 16 * rate (m+1) = rate m := by
  rw [rate,rate,show order (m+1) = order m + 4 by unfold order; omega,pow_add]
  ring

def Invariant (P : Resolution M) : Prop :=
  ∀ n t x, P.low n (M.V t x) = M.V t (P.low n x)

theorem tomita_invariant [CompleteSpace E] {N : VonNeumannAlgebra E} {Ω : E}
    (h : Modular.Cyclic N Ω) (h' : Modular.Cyclic N.commutant Ω) :
    (Modular.tomitaResolution h h').Invariant :=
  Modular.motion_low_apply _

/-- Order m still leaves enough decay for one more derivative. -/
def Higher (P : Resolution M) (m : ℕ) (A : ℝ) (x : E) : Prop :=
  ∀ n, ‖P.high n x‖ ≤ A * rate m ^ n

namespace Higher

theorem nonneg (h : P.Higher m A x) : 0 ≤ A := by
  simpa only [pow_zero,mul_one] using (norm_nonneg _).trans (h 0)

theorem tail (h : P.Higher m A x) : P.Tail A x :=
  fun n => (h n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (rate_pos m).le (rate_bound m) n) h.nonneg)

theorem increment (h : P.Higher (m+1) A x) (n : ℕ) :
    dist (M.J (P.low n x)) (M.J (P.low (n+1) x)) ≤ 16 * A * rate m ^ n := by
  have hd := HasDerivAt.fun_sub (P.smooth (n+1) x) (P.smooth n x)
  have he : M.J (P.low (n+1) (P.high n x)) =
      M.J (P.low (n+1) x) - M.J (P.low n x) := by
    rw [high_apply,map_sub,P.nested]
    apply P.generator
    simpa only [map_sub] using hd
  rw [dist_comm,dist_eq_norm,← he]
  refine (P.bound (n+1) _).trans ((mul_le_mul_of_nonneg_left (h n)
    (by positivity : 0 ≤ (16:ℝ)^(n+1))).trans_eq ?_)
  rw [pow_succ,← rate_succ m,mul_pow]
  ring

variable [CompleteSpace E]

theorem next (h : P.Higher (m+1) A x) (hc : P.Invariant) :
    P.Higher m (32*A) (M.J x) := by
  have hq : rate m < 1 := (rate_bound m).trans_lt (by norm_num)
  have ht : Tendsto (fun n => M.J (P.low n x)) atTop (𝓝 (M.J x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (32*A)
    rw [mul_zero] at hlim
    exact squeeze_zero (fun _ => dist_nonneg) h.tail.graph.2 hlim
  intro n
  have hv := (P.low n).hasFDerivAt.comp_hasDerivAt 0 h.tail.graph.1
  change HasDerivAt (fun t => P.low n (M.V t x)) (P.low n (M.J x)) 0 at hv
  simp_rw [hc n] at hv
  rw [high_apply,← P.generator _ _ hv,← dist_eq_norm,dist_comm]
  refine (dist_le_of_le_geometric_of_tendsto _ _ hq h.increment ht n).trans ?_
  rw [div_le_iff₀ (sub_pos.mpr hq)]
  have hb := mul_le_mul_of_nonneg_left
    (show (1:ℝ)/2 ≤ 1-rate m by linarith [rate_bound m])
    (mul_nonneg (mul_nonneg (by norm_num) h.nonneg) (pow_nonneg (rate_pos m).le n) :
      0 ≤ 32*A*rate m^n)
  exact le_trans (le_of_eq (by ring)) hb

theorem iterate (h : P.Higher m A x) (hc : P.Invariant) :
    M.DifferentiableVector (M.J^[m] x) ∧
      ‖M.J^[m] x‖ ≤ 64^m * (‖x‖ + A) := by
  induction m generalizing x A with
  | zero =>
    rw [Function.iterate_zero_apply,pow_zero,one_mul]
    exact ⟨h.tail.graph.1,le_add_of_nonneg_right h.nonneg⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨hd,hb⟩ := ih (h.next hc)
    refine ⟨hd,hb.trans ?_⟩
    rw [pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [h.tail.norm_le,norm_nonneg x]) (by positivity)

end Higher
end UniqueCFT.Diamond.Domain.Resolution
end
