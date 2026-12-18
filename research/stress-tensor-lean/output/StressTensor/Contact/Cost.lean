module

public import StressTensor.Contact.Sample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Cancel the shell volumes and the magnetic units in three cases.
The distant case cancels the first magnetic arm before summing the
radius of the second insertion. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open UniqueCFT.Report.Response QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {ℓ : ℝ × ℝ} {m n t l : ℕ} {R M a Z : ℝ}
    {c : Control ν ℓ m R M} {A : Tensor} {w : Fin m → Site → ℝ}

namespace Control

variable (c : Control ν ℓ m R M)

def step (a : ℝ) (t : ℕ) := a^3 * (a*t)^c.exponent
def variationCost := c.P * c.weight * c.product 2 * c.D
def crowdedCost := (c.P * c.weight^2 * c.product 4 * (c.b:ℝ)^3) * (R^2 * c.D^2)
def distantCost := (c.C * c.P * c.weight^2 * c.product 1 * 8) * (R^2 * c.D^2)

theorem crowded_nonneg : 0 ≤ c.crowdedCost := by
  have := c.Ppos
  have := c.product_pos 4
  unfold crowdedCost
  positivity

theorem distant_nonneg : 0 ≤ c.distantCost := by
  have := c.Cpos
  have := c.Ppos
  have := c.product_pos 1
  unfold distantCost
  positivity

theorem variation_pos : 0 < c.variationCost := by
  have := c.Ppos
  have := c.weight_pos
  have := c.product_pos 2
  have := c.Dpos
  unfold variationCost
  positivity

theorem step_pos (ha : 0 < a) (ht : 0 < t) : 0 < c.step a t := by unfold step; positivity

theorem b_pos : 0 < c.b := (by decide : 0 < 2).trans_le c.aspect

theorem widen (t : ℕ) : t ≤ c.b*t := Nat.le_mul_of_pos_left t c.b_pos

end Control

namespace Sample

variable (h : Sample c a Z n w A)
include h

theorem variation_scale (ht : 0 < t) (hu : a*t ≤ 1) :
    c.P / (t:ℝ)^3 * (c.weight * amplitude ν a Z t * (a*t) * c.product 2) ≤
      c.variationCost * c.step a t := by
  have ha := h.packet.mesh
  have := c.Ppos
  have := c.weight_pos
  have := c.product_pos 2
  calc
    _ = (c.P * c.weight * c.product 2 * a^3) * (a*t * (Z * arm ν t)) := by
      unfold amplitude
      field_simp
    _ ≤ (c.P * c.weight * c.product 2 * a^3) * (c.D * (a*t)^c.exponent) :=
      mul_le_mul_of_nonneg_left (h.growth.variation ht hu c.exponent_le) (by positivity)
    _ = _ := by unfold Control.variationCost Control.step; ring

theorem crowded_scale (ht : 0 < t) (hu : a*t ≤ 1) :
    c.P / (t:ℝ)^3 * (c.weight * amplitude ν a Z t *
      (c.weight * amplitude ν a Z (c.b*t) * c.product 4)) ≤ c.crowdedCost * c.step a t := by
  have ha := h.packet.mesh
  have hz := h.packet.unit
  have := c.Ppos
  have := c.weight_pos
  have := c.product_pos 4
  have := amplitude_pos ν ha hz ht
  have hp := h.growth.pair ht le_rfl (hu.trans c.radius)
    c.exponent_pos c.exponent_le c.exponent_zeta
  rw [div_self (by positivity : (t:ℝ) ≠ 0), Real.one_rpow, one_mul] at hp
  have hp' := hp.trans (mul_le_of_le_one_right (by positivity) hu)
  let d := c.P * c.weight^2 * c.product 4 * (c.b:ℝ)^3 * a^3
  calc
    _ ≤ c.P / (t:ℝ)^3 * (c.weight * amplitude ν a Z t *
        (c.weight * ((c.b:ℝ)^3 * amplitude ν a Z t) * c.product 4)) := by
      gcongr
      exact amplitude_multiple ν ha hz c.b_pos t
    _ = d * ((a*t)^3 * (Z * arm ν t)^2) := by
      unfold d amplitude
      field_simp
    _ ≤ d * (R^2 * c.D^2 * (a*t)^c.exponent) :=
      mul_le_mul_of_nonneg_left hp' (by unfold d; positivity)
    _ = _ := by unfold Control.crowdedCost Control.step d; ring

theorem distant_scale (ht : 0 < t) (hl : c.b*t ≤ l) (hn : l < n) :
    c.C * ((t:ℝ)/l)^c.ζ * (arm ν l / arm ν t) *
      (c.P / (t:ℝ)^3 * (c.weight * amplitude ν a Z t)) *
      (c.weight * amplitude ν a Z (2*l) * c.product 1) ≤
      c.distantCost * c.step a t * (a*l) := by
  have ha := h.packet.mesh
  have hz := h.packet.unit
  have htl := (c.widen t).trans hl
  have hl' := ht.trans_le htl
  have := c.Ppos
  have := c.weight_pos
  have := c.Cpos
  have := c.product_pos 1
  have h₁ := arm_pos ν t
  have h₂ := arm_pos ν l
  have := amplitude_pos ν ha hz ht
  have hp := h.growth.pair ht htl
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn.le) ha.le).trans h.upper)
    c.exponent_pos c.exponent_le c.exponent_zeta
  let d := c.C * c.P * c.weight^2 * c.product 1 * 8 * a^3
  calc
    _ ≤ c.C * ((t:ℝ)/l)^c.ζ * (arm ν l / arm ν t) *
        (c.P / (t:ℝ)^3 * (c.weight * amplitude ν a Z t)) *
        (c.weight * ((2:ℝ)^3 * amplitude ν a Z l) * c.product 1) := by
      gcongr
      simpa only [Nat.cast_ofNat] using amplitude_multiple ν ha hz (by decide : 0 < 2) l
    _ = d * (((t:ℝ)/l)^c.ζ * ((a*l)^3 * (Z * arm ν l)^2)) := by
      unfold d amplitude
      field_simp
      ring
    _ ≤ d * (R^2 * c.D^2 * (a*t)^c.exponent * (a*l)) :=
      mul_le_mul_of_nonneg_left hp (by unfold d; positivity)
    _ = _ := by unfold Control.distantCost Control.step d; ring

end Sample
end StressTensor.Contact
end
