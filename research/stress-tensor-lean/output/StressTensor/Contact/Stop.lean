module

public import StressTensor.Contact.Uniform
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Stop halving when a shell meets a doubled support cube. At that
step remove the entire inner region at once. No copy of the terminal
cost is charged to smaller shells. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter MeasureTheory UniqueCFT.Mixing QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open StressTensor.Mirror (Frame Character)
open StressTensor.Unit (Cell)
open StressTensor.Agreement (dyadic_sum dyadicCost)

variable {ν : CriticalState} {ℓ : ℝ × ℝ} {m n t : ℕ} {R M a Z B θ : ℝ}
    {c : Control ν ℓ m R M} {A : Tensor} {w : Fin m → Site → ℝ}
    {P : Cell} {o : Origin ν} {k : Frame}

def stopped (r : ℝ) (t : ℕ) : ℕ := if 2*r ≤ (t:ℝ) then t else 0

theorem stopped_zero (r : ℝ) : stopped r 0 = 0 := by simp [stopped]

private theorem half_lt (t : ℕ) :
    (↑(t/2):ℝ) ≤ (t:ℝ)/2 ∧ (t:ℝ)/2 < (↑(t/2):ℝ)+1 := by
  constructor
  · rw [le_div_iff₀' (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast (show 2*(t/2) ≤ t by omega)
  rw [div_lt_iff₀' (by norm_num : (0:ℝ) < 2)]
  exact_mod_cast (show t < 2*(t/2+1) by omega)

namespace Origin

variable (h : Sample (o.attach c) a Z n w A) (hp : ControlledAt ν P θ B a⁻¹)
    (hk : Character k (P.value a⁻¹)) (hB : 0 < B)
include h hp hk hB

theorem stopped_increment (ht : 0 < t) (hu : a*t ≤ 1) :
    |readingCut ν (P.value a⁻¹) w n (stopped (P.radius a⁻¹) (t/2)) -
      readingCut ν (P.value a⁻¹) w n (stopped (P.radius a⁻¹) t)| ≤
      B / c.P * (1 + m*(o.attach c).labelCost) * a^3 * (a*t)^(o.exponent-θ) := by
  have ha := h.packet.mesh
  have hc := c.Ppos
  have hm := (o.attach c).label_pos
  obtain ⟨hr,hh⟩ := hp
  simp only [inv_inv] at hh
  have hx := hh t (by positivity) hu
  obtain ⟨h₁,h₂⟩ := half_lt t
  by_cases hj : 2*P.radius a⁻¹ ≤ (t:ℝ)
  · rw [stopped,stopped,ite_eq_left hj]
    split
    · rename_i hf
      have hi : P.radius a⁻¹ ≤ (t:ℝ)/4 := by linarith only [hf,h₁]
      have hs : ⌊(t:ℝ)/4⌋₊ < t/2 := by
        have he : (⌊(t:ℝ)/4⌋₊:ℝ) < (↑(t/2):ℝ) := by
          linarith only [hr,hi,h₂,hf,Nat.floor_le (by positivity : 0 ≤ (t:ℝ)/4)]
        exact_mod_cast he
      exact step_projection h (by omega) ht hu (P.support a⁻¹) hk hB
        ((Cell.inside_box _).mono hi) hs (hx.2 hi)
    rename_i hf
    have hi : (t:ℝ) ≤ 8 * P.radius a⁻¹ := by linarith only [hr,h₂,not_le.mp hf]
    have hs : ⌊P.radius a⁻¹⌋₊ ≤ t :=
      Nat.floor_le_of_le (by linarith only [hr,hj])
    have hf' : SpinLocal (box t) (P.value a⁻¹) :=
      (P.support _).mono (fun _ he => mem_box_iff_latticeRadius_le.mpr
        ((mem_box_iff_latticeRadius_le.mp he).trans hs))
    refine step_norm h (Nat.zero_le _) ht hu hk hB hf' ?_
    have he : Mirror.reading ν hf' = Mirror.reading ν (P.support a⁻¹) := by
      exact Lp.ext ((Mirror.reading_ae ν hf').trans (Mirror.reading_ae ν (P.support a⁻¹)).symm)
    rw [he]
    exact hx.1 hi
  have hj' : ¬2*P.radius a⁻¹ ≤ (↑(t/2):ℝ) := fun h' =>
    hj (h'.trans (Nat.cast_le.mpr (by omega : t/2 ≤ t)))
  rw [stopped,stopped,ite_eq_right hj,ite_eq_right hj',sub_self,abs_zero]
  positivity

theorem remove (hθ : θ < o.exponent) (ht : 2*P.radius a⁻¹ ≤ (t:ℝ)) (hu : a*t ≤ 1) :
    |readingCut ν (P.value a⁻¹) w n 0 - readingCut ν (P.value a⁻¹) w n t| ≤
      (B / c.P * (1 + m*(o.attach c).labelCost) * dyadicCost (o.exponent-θ)) *
        a^3 * (a*t)^(o.exponent-θ) := by
  have ha := h.packet.mesh
  have hc := c.Ppos
  have hm := (o.attach c).label_pos
  have hh := dyadic_sum (fun i => readingCut ν (P.value a⁻¹) w n (stopped (P.radius a⁻¹) i))
    ha (C := B / c.P * (1 + m*(o.attach c).labelCost) * a^3) (by positivity)
    (sub_pos.mpr hθ) (fun _ => stopped_increment h hp hk hB) t hu
  rw [stopped_zero,stopped,ite_eq_left ht] at hh
  exact hh.trans_eq (by ring)

end Origin
end StressTensor.Contact
end
