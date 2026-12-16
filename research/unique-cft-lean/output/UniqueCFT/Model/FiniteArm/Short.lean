module

public import UniqueCFT.Entropy.Pulse.Short.Amplitude
public import UniqueCFT.Model.RowSpeed
public import UniqueCFT.Selection.FiniteArm.Absorption
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a fixed positive dyadic step, use the entire stationary shoulder
as the pressure width. The bound for a straight word has only one
inverse power of the speed margin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord PulseWord.Algebra
open Selection.FiniteArm SharedRows

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {Ω : H} {N : Net H} {R : ℝ}
    {r : RailSchedule N Ω R} {v : Vacuum Ω} {G : ℝ → ℝ} {w : Path}

theorem Budget.dyadic_word (b : Budget r v G) {n m : ℕ} (hm : 0 < m)
    (s : Speed R (2*dyadic n*R) (shoulder m) (velocity R m))
    (hw : Path.Straight w) (hlen : (Path.endpoint w).length ≤ 16) :
    |(r.scale v s).signed w| ≤
      131072 * (dyadic n ^ 2 / fraction m) * G ((1/2)*(fraction m * dyadic n)*R) := by
  let ρ := (1/2)*(fraction m * dyadic n)*R
  let h := 2*dyadic n*R
  have hr := s.radius
  have hl := dyadic_pos n
  have he := fraction_pos m
  have hρ : 0 < ρ := by unfold ρ; positivity
  have ha : ρ ≤ 2*R*fraction m := by
    unfold ρ
    linarith only [mul_le_mul_of_nonneg_left (dyadic_one n) (mul_pos hr he).le,
      mul_pos hr he]
  have hb := ha.trans (mul_le_of_le_one_right (mul_pos two_pos hr).le (fraction_le m))
  have hd : ρ = (2*R)/2^(n+2*m+2) := by
    unfold ρ fraction dyadic
    simp only [div_pow,one_pow]
    rw [pow_add,pow_add,mul_comm 2 m,pow_mul]
    field_simp
  have ht : ρ^2 ≤ (2*R)*(1-R*|velocity R m|)*(2*R) := by
    rw [← margin hr hm,sq]
    exact mul_le_mul ha hb hρ.le (hρ.le.trans ha)
  have hu : duration h w ≤ 16*h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) s.step.le
  have hv := duration_nonneg s.step.le w
  refine (b.uniform_word_cost s hw hρ (by unfold ρ SharedRows.shoulder; exact le_of_eq (by ring))
    hb ht ⟨_,hd⟩).trans ?_
  calc
    _ ≤ G ρ / ((2*R)*ρ) * (2*(16*h*(2/R*(16*h)^2))) := by
      have hG := b.nonneg ρ
      have hh : 0 < h := s.step
      gcongr
    _ = 131072 * (dyadic n ^ 2 / fraction m) * G ρ := by
      unfold h ρ
      field_simp
      ring

end UniqueCFT.Entropy.Pulse.Short
end
