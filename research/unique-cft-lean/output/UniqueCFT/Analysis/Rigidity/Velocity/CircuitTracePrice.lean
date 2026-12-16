module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSignedPrice
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-! Rates indexed by a scalar quantity constant between occupied
sites. Taking exponential increments on the occupied sites realizes
that quantity as a sequence of logarithmic gap lengths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Real
open scoped Classical RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℕ → E} {n : ℕ} {J : Fin (n+1) → E} {w α : Fin (n+1) → ℝ}
    {s : Finset ℕ} {q : ℕ × ℕ} {u : ℝ → ℝ} {C ε : ℝ}

def logClock (s : Finset ℕ) (r : ℕ → ℝ) (k : ℕ) :=
  ∑ j ∈ range k, if j ∈ s then exp (r j) else 0

theorem logClock_gap (r : ℕ → ℝ) (hq : q ∈ gaps s) :
    log ‖chord (logClock s r) q‖ = r q.1 := by
  have hm := (mem_product.mp (mem_filter.mp hq).1).1
  have ht := (mem_filter.mp hq).2.1
  have hh : chord (logClock s r) q = exp (r q.1) := by
    rw [chord,logClock,logClock,←sum_Ico_eq_sub _ ht.le,
      sum_eq_single_of_mem q.1 (mem_Ico.mpr ⟨le_rfl,ht⟩),ite_eq_left hm]
    intro j hj he
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
    exact ite_eq_right fun h => ((mem_filter.mp hq).2.2 j h).elim
      (fun hj' => he (hj'.antisymm h₁)) h₂.not_ge
  rw [hh,norm_eq_abs,abs_of_pos (exp_pos _),log_exp]

def tracePrice (s : Finset ℕ) (r ρ : ℕ → ℝ) :=
  ∑ i ∈ bendSites s, max 0 ((r i - r (i-1))*ρ i)

theorem signedTime_logClock (r ρ : ℕ → ℝ)
    (hr : ∀ q ∈ gaps s, r (q.2-1) = r q.1) :
    signedTime (logClock s r) s ρ = tracePrice s r ρ := by
  apply sum_congr rfl
  intro i hi
  obtain ⟨⟨a,ha,h₁⟩,⟨b,hb,h₂⟩⟩ := bendSites_iff.mp hi
  have he : nextLog (logClock s r) s i = r i := by
    rw [←h₂,nextLog_eq _ hb,logClock_gap _ hb]
  have he' : prevLog (logClock s r) s i = r (i-1) := by
    rw [←h₁,prevLog_eq _ ha,logClock_gap _ ha,hr a ha]
  rw [he,he']

theorem trace_charge (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ α i)
    (hJ : net J w = 0) (hm : (∑ i, w i * ⟪J i,p i⟫) = -(∑ i, w i * α i))
    (hε : 0 ≤ ε) (hu : Blend u C ε) (r : ℕ → ℝ)
    (hr : ∀ q ∈ gaps (sites Fin.val w), r (q.2-1) = r q.1) :
    (∑ q ∈ gaps (sites Fin.val w), ⟪flow Fin.val J w q.1,chord p q⟫) ≤
      charge p J w (fun q => u (r q.1)) +
        ε * tracePrice (sites Fin.val w) r (residual p Fin.val J w α) := by
  have ht := signed_charge hw ha hJ hm hε hu (logClock (sites Fin.val w) r)
  rw [signedTime_logClock r _ hr] at ht
  refine ht.trans_eq (congrArg (· + _) ?_)
  exact sum_congr rfl fun _ hq => by simp only [logClock_gap r hq]

end UniqueCFT.Rigidity.Velocity.Circuit
end
