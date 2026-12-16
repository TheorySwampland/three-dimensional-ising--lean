module

public import UniqueCFT.Entropy.WordArm
public import UniqueCFT.Entropy.Isolated.Window
import Mathlib.Tactic.Linarith

/-! A finite summation for the cost of adjoining one remote window.
Each local test is moved to the other side by conditional symmetry.
The resulting increments telescope on one fixed remote algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open PulseWord.Algebra Filter
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q F V : VonNeumannAlgebra H} {D : ℕ → VonNeumannAlgebra H}
    {c b : ℝ}

/-- A finite probe fits into the next stage. Its marginal information
gain on adjoining the remote window costs at most one full step. -/
theorem strip_step (hΩ : ‖Ω‖ = 1) (hp : Approximable P) (hv : Approximable V)
    (hpq : P ≤ Q) (ha : Apart Q V) (hf : Factor F) (hi : F ≤ Q) (hd : Apart P F) :
    change Ω F P (join P V) ≤ chargeAt Ω P Q V := by
  have hu := ha.mono hpq le_rfl
  apply (hp.test_le hΩ hv hf le_rfl hu hd (ha.symm.mono le_rfl hi)).trans
  exact chargeAt_le_of_interval hΩ le_rfl (join_le.mpr ⟨hpq,hi⟩) hu ha

theorem strip_sum (v : Vacuum Ω) (hv : Approximable V) (hm : Monotone D)
    (n : ℕ) (hd : Apart (D n) V)
    (h : ∀ i < n, ENNReal.ofReal c ≤ chargeAt Ω (D i) (D (i+1)) V) :
    ENNReal.ofReal (n*c) ≤ chargeAt Ω (D 0) (D n) V := by
  obtain ⟨S,hs⟩ := hv
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := hm (Nat.le_succ n)
    rw [Transfers.inclusion (v.recovery.single hs) hs v.unit (hm (Nat.zero_le n)) ht hd,
      Nat.cast_succ,add_mul,one_mul]
    exact ENNReal.ofReal_add_le.trans
      (add_le_add (ih (hd.mono ht le_rfl) (fun i hi => h i (Nat.lt_succ_of_lt hi)))
        (h n (Nat.lt_succ_self _)))

theorem strip_bound (v : Vacuum Ω) (hv : Approximable V) (hm : Monotone D)
    (n : ℕ) (hd : Apart (D n) V) (hb : 0 ≤ b)
    (hu : ∀ X, Factor X → X ≤ V → mutualInfo Ω X (D n) ≤ b)
    (h : ∀ i < n, ∃ F, Factor F ∧ F ≤ D (i+1) ∧ Apart (D i) F ∧ Approximable (D i) ∧
      c ≤ mutualInfo Ω F (join (D i) V) - mutualInfo Ω F (D i)) :
    (n:ℝ) * c ≤ b := by
  apply (ENNReal.ofReal_le_ofReal_iff hb).mp
  have ht (i : ℕ) (hi : i < n) :
      ENNReal.ofReal c ≤ chargeAt Ω (D i) (D (i+1)) V := by
    obtain ⟨F,hf,hi',ha,hp,he⟩ := h i hi
    exact (ENNReal.ofReal_le_ofReal he).trans (strip_step v.unit hp hv
      (hm (Nat.le_succ i)) (hd.mono (hm hi) le_rfl) hf hi' ha)
  apply (strip_sum v hv hm n hd ht).trans
  apply chargeAt_le
  intro X hx hi
  exact ENNReal.ofReal_le_ofReal ((sub_le_self _ (mutual_nonneg v.unit _ _)).trans (hu X hx hi))

/-- Fixed horizontal margins disappear when the number of periods
grows. No rate of convergence of finite-window information is used. -/
theorem strip_asymptotic {L K R C : ℝ}
    (h : ∀ n : ℕ, (n:ℝ) * c ≤ C * (1 + ((n:ℝ)*L + 2*K)/R)) :
    c ≤ L * (C/R) := by
  by_contra! hn
  obtain ⟨n,hn'⟩ := exists_nat_gt ((C * (1 + 2*K/R))/(c-L*(C/R)))
  have he := (div_lt_iff₀ (sub_pos.mpr hn)).mp hn'
  simp only [div_eq_mul_inv] at he
  have hh := h n
  simp only [div_eq_mul_inv] at hh
  linarith only [he,hh]

end UniqueCFT.Entropy.Isolated
end
