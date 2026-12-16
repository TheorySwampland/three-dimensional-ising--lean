module

public import UniqueCFT.Entropy.Pulse.Short.PeriodCost
import Mathlib.Tactic.Linarith

/-! Compare a bent pair to its flat reference by subtracting two
nonnegative charges measured from the same smaller pair. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra
open Filter Set
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {R : ℝ}
open Geometry.Pulse.Short PulseWord MeasureTheory


variable [TopologicalSpace.SeparableSpace H] {r : RailSchedule N Ω R}
    {v : Vacuum Ω} {G : ℝ → ℝ} {L ε ρ m B : ℝ}
    {i j : Rails.GuardedPair (2*R) L}


private theorem common_bounds {x y a B : ℝ} (hx : |x| ≤ B) (hy : |y-a| ≤ B) :
    (0 - min 0 x ≤ B ∧ max a y - a ≤ B) ∧
    (x - min 0 x ≤ B ∧ max a y - y ≤ B) := by
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have hB := (abs_nonneg _).trans hx
  rw [min_def, max_def]
  split_ifs <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem Budget.short_signed (b : Budget r v G) (d : Tracks i.val ε m)
    (dg : i.val.g = fun _ => 0) (dk : i.val.k = fun _ => 2*R)
    (e : Tracks j.val ε m) (hp : 0 < ρ) (hw : ρ ≤ m)
    (hs : ρ ≤ 2*R) (hn : ρ^2 ≤ (2*R)*ε*(2*R)) (hρ : ∃ n : ℕ, ρ = (2*R)/2^n)
    (hb : ∀ x ∈ Ioo 0 L, |j.val.g x| ≤ B ∧ |j.val.k x - 2*R| ≤ B) :
    |((r.windows L).family v).signed i j| ≤ G ρ / ((2*R)*ρ) * (2*(L*B)) := by
  let c : Rails.GuardedPair (2*R) L :=
    ⟨i.val.smaller j.val, i.property.smaller j.property⟩
  have hi : c ≤ i := i.val.smaller_left j.val
  have hj : c ≤ j := i.val.smaller_right j.val
  have hz (x : ℝ) (hx : depth L x ≤ m) : j.val.g x = 0 ∧ j.val.k x = 2*R :=
    ⟨e.top.stationary x hx, (sub_eq_zero.mp (e.bottom.stationary x hx)).symm⟩
  have h₁ := b.short_cost (B := B) d hi hp hw hs hn hρ
    (fun x hx => by simp [c, Rails.smaller, dg, dk, (hz x hx).1, (hz x hx).2])
    (fun x hx => by
      simp only [c, Rails.smaller, dg, dk]
      exact (common_bounds (hb x hx).1 (hb x hx).2).1)
  have h₂ := b.short_cost (B := B) e hj hp hw hs hn hρ
    (fun x hx => by simp [c, Rails.smaller, dg, dk, (hz x hx).1, (hz x hx).2])
    (fun x hx => by
      simp only [c, Rails.smaller, dg, dk]
      exact (common_bounds (hb x hx).1 (hb x hx).2).2)
  have h₃ : 0 ≤ ((r.windows L).family v).cost c i := ENNReal.toReal_nonneg
  have h₄ : 0 ≤ ((r.windows L).family v).cost c j := ENNReal.toReal_nonneg
  rw [((r.windows L).family v).signed_eq v hi hj]
  exact abs_le.mpr ⟨by linarith only [h₁,h₄], by linarith only [h₂,h₃]⟩

end UniqueCFT.Entropy.Pulse.Short
end
