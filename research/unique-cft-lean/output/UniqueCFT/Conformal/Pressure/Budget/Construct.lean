module

public import UniqueCFT.Conformal.Pressure.Budget.Comparison
public import UniqueCFT.Conformal.Pressure.Budget.Hat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A quantitative plate from one isolated tube. Its shape and
allowable height are fixed multiples of the physical width. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra Pulse Isolated Set
open UniqueCFT.Modular.Inclusion
open scoped ENNReal

def weight : ℝ := 2 / ((W 1/256) * (W 1/1024))

theorem weight_pos : 0 < weight := by
  have h := W_pos one_pos
  unfold weight
  positivity

theorem W_mul (ρ : ℝ) : W ρ = W 1 * ρ := by
  unfold W
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H}
    {g : ℝ → ℝ} {a s ρ r : ℝ}

structure Cheap (G : Ground H) (ρ r : ℝ) (g : ℝ → ℝ) : Prop where
  positive : 0 < ρ
  radius : r ∈ Ioo (W ρ/32) (W ρ/16)
  isolated : BoundAt G.vacuum (planeNet G.net) g r
  nonneg : 0 ≤ seriesCost r (W ρ/4) g

namespace Cheap

variable (h : Cheap G ρ r g) (K : Kinematics G) (v : Vacuum G.vacuum)
    (hl : Sweep.PlanarLocal (planeNet G.net)) (hh : HorizontalRemoval G.net)

include h K v hl hh in
theorem cap :
    stepCost G.vacuum (oppositeCut G.net) (G.net.alg (rest (W ρ/2)))
      (hat (W ρ) (W ρ/32)) (hat (W ρ) (W ρ/32)) ≤ ENNReal.ofReal (seriesCost r (W ρ/4) g) :=
  price K v hl hh (W_pos h.positive) h.radius h.isolated
    (hat_direction (W_pos h.positive) _) (hat_support _) (hat_size (W_pos h.positive))

def budget : FlatBudget G (Icc (-(W ρ/256)) (W ρ/256)) where
  test := G.net.alg (rest (W ρ))
  large := G.net.alg (rest (W ρ/2))
  inner := hat (W ρ) (W ρ/64)
  outer := hat (W ρ) (W ρ/32)
  width := W ρ/256
  height := W ρ/1024
  positive := div_pos (W_pos h.positive) (by norm_num)
  cover := hat_cover (W_pos h.positive)
  window := hat_window K hl hh (W_pos h.positive)
  spatial := rest_test hl (W_pos h.positive)
  finite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.cap K v hl hh)

def plate : Plate G ρ (weight * seriesCost r (W ρ/4) g) where
  radius := W ρ/256
  positive := div_pos (W_pos h.positive) (by norm_num)
  d := h.budget K v hl hh
  price := by
    have hfee := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.cap K v hl hh)).trans_eq
      (ENNReal.toReal_ofReal h.nonneg)
    have hw := W_pos h.positive
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfee zero_le_two)
      (show 0 ≤ (W ρ/256)*(W ρ/1024) by positivity)).trans_eq ?_
    rw [weight,W_mul ρ]
    ring

end Cheap

theorem Comparison.rate {K : Kinematics G} (h : Comparison G a) (D : CutData K.system) (v : Vacuum G.vacuum)
    (hl : Sweep.PlanarLocal (planeNet G.net)) (hh : HorizontalRemoval G.net)
    (ht : ∀ L, RailTests G.net a L) (hc : Cheap G ρ r g) :
    Rate G a ρ s ((weight * seriesCost r (W ρ/4) g) / (s*ρ)) :=
  (hc.plate K v hl hh).rate D v (mul_nonneg weight_pos.le hc.nonneg) ht
    (fun p => h.compares _ rfl rfl rfl p)

end UniqueCFT.Entropy.Pressure.Budget
end
