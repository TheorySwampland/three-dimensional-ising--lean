module

public import StressTensor.ParityBridge.Basic
public import StressTensor.Cone.Test
import Mathlib.Algebra.Ring.Commute

/-! Characters of a folded continuum word under spin reversal and the first two mirrors.
The sign in the fourth row of the folded test is retained. -/

@[expose] public section
noncomputable section
namespace StressTensor.ParityBridge

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial StressTensor.Cone StressTensor.Separation

def flipSign : Fin 4 → ℝ := fun _ => -1
def firstSign : Fin 4 → ℝ := ![1, -1, 1, -1]
def secondSign : Fin 4 → ℝ := ![1, 1, -1, -1]

def character (s : Fin 4 → ℝ) (p : Fin 4 → ℕ) : ℝ :=
  s 0 ^ p 0 * s 1 ^ p 1 * s 2 ^ p 2 * s 3 ^ p 3

theorem reading_first (c : Fin 4) (f : RealTest) (ω : TemperedField) :
    reading c f ((mirror (axis 0)).sample ω) = firstSign c * reading c f ω := by
  have h (g : Fin 4) : (mirror (axis 0)).sample ω (image g f) = ω (image (op g 1) f) :=
    congrArg ω (image_op g 1 f)
  rw [reading_eq, reading_eq, h, h, h]
  change Route.channel (ω (image 1 f)) _ _ _ c = _
  fin_cases c <;> norm_num [op, Route.channel, firstSign] <;> ring

theorem reading_second (c : Fin 4) (f : RealTest) (ω : TemperedField) :
    reading c f ((mirror (axis 1)).sample ω) = secondSign c * reading c f ω := by
  have h (g : Fin 4) : (mirror (axis 1)).sample ω (image g f) = ω (image (op g 2) f) :=
    congrArg ω (image_op g 2 f)
  rw [reading_eq, reading_eq, h, h, h]
  change Route.channel (ω (image 2 f)) _ _ _ c = _
  fin_cases c <;> norm_num [op, Route.channel, secondSign] <;> ring

variable {n : ℕ} {c : Fin n → Fin 4}

private theorem character_count (s : Fin 4 → ℝ) (l : List (Fin 4)) :
    (l.map s).prod = character s (fun i => l.count i) := by
  induction l with
  | nil => simp [character]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    fin_cases i <;> norm_num [character, List.count_cons, pow_succ] <;> ring

private theorem sign_power {x : ℝ} (h : x = 1 ∨ x = -1) (k : ℕ) : x ^ k = x ^ (k % 2) := by
  rcases h with rfl | rfl
  · simp
  exact neg_one_pow_eq_pow_mod_two k

theorem signed_word (s : Fin 4 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (τ : TemperedField → TemperedField)
    (h : ∀ j u ω, reading j u (τ ω) = s j * reading j u ω)
    (c : Fin n → Fin 4) (f : Fin n → RealTest) (ω : TemperedField) :
    word c f (τ ω) = character s (parity c) * word c f ω := by
  simp only [word, h, Finset.prod_mul_distrib]
  congr 1
  rw [← Fin.prod_ofFn]
  have he := character_count s (List.ofFn c)
  rw [List.map_ofFn] at he
  refine he.trans ?_
  unfold character parity
  rw [sign_power (hs 0), sign_power (hs 1), sign_power (hs 2), sign_power (hs 3)]

theorem word_flip_character (c : Fin n → Fin 4) (f : Fin n → RealTest) (ω : TemperedField) :
    word c f (-ω) = character flipSign (parity c) * word c f ω :=
  signed_word flipSign (fun _ => Or.inr rfl) (fun η => -η)
    (fun j u η => by rw [reading_neg, flipSign, neg_one_mul]) c f ω

theorem word_first_character (c : Fin n → Fin 4) (f : Fin n → RealTest) (ω : TemperedField) :
    word c f ((mirror (axis 0)).sample ω) = character firstSign (parity c) * word c f ω :=
  signed_word firstSign (by intro i; fin_cases i <;> norm_num [firstSign])
    (mirror (axis 0)).sample reading_first c f ω

theorem word_second_character (c : Fin n → Fin 4) (f : Fin n → RealTest) (ω : TemperedField) :
    word c f ((mirror (axis 1)).sample ω) = character secondSign (parity c) * word c f ω :=
  signed_word secondSign (by intro i; fin_cases i <;> norm_num [secondSign])
    (mirror (axis 1)).sample reading_second c f ω

theorem word_neg (h : parity c = first ∨ parity c = second) (f : Fin n → RealTest)
    (ω : TemperedField) : word c f (-ω) = word c f ω := by
  rw [word_flip_character]
  rcases h with h | h <;> rw [h] <;> norm_num [character, flipSign, first, second]

theorem word_first (h : parity c = first ∨ parity c = second) (f : Fin n → RealTest)
    (ω : TemperedField) : word c f ((mirror (axis 0)).sample ω) = -word c f ω := by
  rw [word_first_character]
  rcases h with h | h <;> rw [h] <;> norm_num [character, firstSign, first, second]

theorem word_second (h : parity c = first ∨ parity c = second) (f : Fin n → RealTest)
    (ω : TemperedField) : word c f ((mirror (axis 1)).sample ω) = -word c f ω := by
  rw [word_second_character]
  rcases h with h | h <;> rw [h] <;> norm_num [character, secondSign, first, second]

end StressTensor.ParityBridge
end
