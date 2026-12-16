module

public import UniqueCFT.Entropy.Pressure.Envelope
public import UniqueCFT.Entropy.Pulse.Platform
public import UniqueCFT.Entropy.Pulse.Charge
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Splitting the height and combining translated changes

Only the mixed comparison of one-sided increments is used. Split the
height into equal parts and dominate each part by an increment at a
common higher background. On enlarging the test the same comparison
in reverse bounds the sum by a single increment of the summed profile.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {U : Profile → VonNeumannAlgebra H} {X : VonNeumannAlgebra H}
    {b f g : Profile}

def stepCost (Ω : H) (U : Profile → VonNeumannAlgebra H) (X : VonNeumannAlgebra H)
    (b f : Profile) := chargeAt Ω (U b) (U (b+f)) X

/-- A one-sided family, parametrized so that increasing the height
enlarges its algebra. -/
structure IncreasingCost (Ω : H) (U : Profile → VonNeumannAlgebra H) : Prop where
  mono : Monotone U
  mixed : ∀ {X b g f}, Direction b → Direction g → Direction f → b ≤ g →
    Apart (U (g+f)) X → stepCost Ω U X b f ≤ stepCost Ω U X g f

theorem Direction.repeat (hf : Direction f) (n : ℕ) : Direction (n • f) := by
  induction n with
  | zero => simpa only [zero_smul] using Direction.zero
  | succ n h => rw [succ_nsmul]; exact h.add hf

theorem Direction.sum {α : Type*} {a : α → Profile} {t : Finset α}
    (ha : ∀ i ∈ t, Direction (a i)) : Direction (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Direction.zero
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (ha _ (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => ha _ (Finset.mem_insert_of_mem hj)))

namespace IncreasingCost

variable (c : IncreasingCost Ω U) (v : Vacuum Ω)

include c v in
theorem vertical (n : ℕ) (hb : Direction b) (hf : Direction f)
    (h : n • f ≤ b) (hp : Apart (U (b+f)) X) :
    chargeAt Ω (U 0) (U (n • f)) X ≤ n • stepCost Ω U X b f := by
  induction n with
  | zero => simp only [zero_smul, chargeAt_self, le_refl]
  | succ n ih =>
    rw [succ_nsmul] at h
    have hn := (le_add_of_nonneg_right hf.nonneg).trans h
    have hu := c.mono (le_add_of_nonneg_right hf.nonneg : n • f ≤ _)
    have hv := hp.mono (c.mono (add_le_add_left hn _)) le_rfl
    rw [succ_nsmul, succ_nsmul]
    exact (chargeAt_subadditive v.unit hv (c.mono (hf.repeat n).nonneg) hu).trans
      (add_le_add (ih hn) (c.mixed (hf.repeat n) hb hf hn hp))

include c v in
theorem horizontal {α : Type*} {a : α → Profile} {t : Finset α} (hb : Direction b)
    (ha : ∀ i ∈ t, Direction (a i)) (he : (∑ i ∈ t, a i) ≤ b)
    (hp : Apart (U (b+b)) X) (hx : Approximable X) :
    (∑ i ∈ t, stepCost Ω U X b (a i)) ≤ stepCost Ω U X b (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero_le
  | @insert i t hi ih =>
    have h₁ := ha i (Finset.mem_insert_self _ _)
    have h₂ : ∀ j ∈ t, Direction (a j) := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hs := Direction.sum h₂
    rw [Finset.sum_insert hi, add_comm] at he
    have h₃ := (le_add_of_nonneg_right h₁.nonneg).trans he
    have h₄ := le_add_of_nonneg_right hs.nonneg (a := b)
    have h₅ := le_add_of_nonneg_right h₁.nonneg (a := b + ∑ j ∈ t, a j)
    have hu := hp.mono (c.mono (add_le_add_right he b)) le_rfl
    rw [← add_assoc] at hu
    rw [Finset.sum_insert hi, add_comm, Finset.sum_insert hi, add_comm (a i)]
    refine (add_le_add (ih h₂ h₃) (c.mixed hb (hb.add hs) h₁ h₄ hu)).trans_eq ?_
    unfold stepCost
    rw [← add_assoc, v.charge_inclusion (c.mono h₄) (c.mono h₅) hu hx]

include c v in
theorem monotone (hb : Direction b) (h : f ≤ b) (hp : Apart (U (b+b)) X) :
    stepCost Ω U X b f ≤ stepCost Ω U X b b :=
  chargeAt_le_of_interval v.unit le_rfl (c.mono (add_le_add_right h b))
    (hp.mono (c.mono (le_add_of_nonneg_right hb.nonneg)) le_rfl) hp

include c v in
theorem copies (n : ℕ) (hb : Direction b) (hf : Direction f)
    (h : n • f ≤ b) (hp : Apart (U (b+b)) X) (hx : Approximable X) :
    n • stepCost Ω U X b f ≤ stepCost Ω U X b b := by
  have he : (∑ _j ∈ Finset.range n, f) ≤ b := by simpa using h
  have hs := c.horizontal v hb (fun _ _ => hf) he hp hx
  simpa using hs.trans (c.monotone v hb he hp)

include c v in
theorem amplitude {t : ℝ} (hb : Direction b) (hf : Direction f)
    (h : f ≤ b) (ht : 0 < t) (hg : f ≤ t • b)
    (hp : Apart (U (b+b)) X) (hx : Approximable X)
    (hd : stepCost Ω U X b b ≠ ⊤) :
    (stepCost Ω U X b f).toReal ≤ 2 * t * (stepCost Ω U X b b).toReal := by
  by_cases h₁ : 1 ≤ 2 * t
  · exact (ENNReal.toReal_mono hd (c.monotone v hb h hp)).trans
      (le_mul_of_one_le_left ENNReal.toReal_nonneg h₁)
  let n := ⌊1/t⌋₊
  have hn : (n:ℝ)*t ≤ 1 := (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
  have hm : 1 < ((n:ℝ)+1)*t := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
  have hl : 1 ≤ (n:ℝ) * (2*t) := by linarith
  have hn' : 0 < (n:ℝ) := pos_of_mul_pos_left (zero_lt_one.trans_le hl) (by positivity)
  have hs : n • f ≤ b := by
    intro x
    change n • f x ≤ b x
    rw [nsmul_eq_mul, ← one_mul (b x)]
    exact (mul_le_mul_of_nonneg_left (hg x) hn'.le).trans (by
      change (n:ℝ) * (t * b x) ≤ _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hn (hb.nonneg x))
  have hle := ENNReal.toReal_mono hd (c.copies v n hb hf hs hp hx)
  rw [nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hle
  apply le_of_mul_le_mul_left _ hn'
  rw [← mul_assoc]
  exact hle.trans (le_mul_of_one_le_left ENNReal.toReal_nonneg hl)

end IncreasingCost
end UniqueCFT.Entropy.Pressure
end
