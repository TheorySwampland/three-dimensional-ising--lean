module

public import UniqueCFT.Conformal.Radial.TurnAction
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The half-period difference changes sign after half a period. If
nonzero, its quarter-period translate is orthogonal to it. The cost of
this translate is less than √2 on the primary space, forcing the half-
period difference to vanish. Iterating halves gives every angle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Real Filter
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace Topology

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} {hμ : IsSubsequentialScalingLimit ν p m μ}
    {hs : IsScaleCovariant μ Δ} {u : Space μ} {i j : Fin 3}

def TurnBound (hμ : IsSubsequentialScalingLimit ν p m μ) (hs : IsScaleCovariant μ Δ)
    (d : ℝ) (i j : Fin 3) : Prop :=
  ∀ u, Primary hμ hs d u → ∀ a : ℝ, 0 ≤ a →
    ‖turn hμ i j a u - u‖ ≤ (71/10*a)*‖u‖

private theorem short_turn (T : Space μ →ₗᵢ[ℝ] Space μ) (hT : T (T u) = -u)
    (h : ‖T u - u‖ ≤ 7/5*‖u‖) : u = 0 := by
  have ho : ⟪T u,u⟫ = 0 := by
    have hq := T.inner_map_map (T u) u
    rw [hT,inner_neg_left,real_inner_comm (T u) u] at hq
    linarith only [hq]
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_sub_sq_real,ho,T.norm_map] at hh
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  exact le_antisymm (by linarith only [hh]) (sq_nonneg _)

theorem TurnBound.halve (h : TurnBound hμ hs d i j) (hij : i ≠ j)
    (hu : Primary hμ hs d u) {a : ℝ} (ha : 0 < a) (hb : a ≤ π/4)
    (hv : turn hμ i j a u = u) : turn hμ i j (a/2) u = u := by
  let w := turn hμ i j (a/2) u - u
  have hw := (hu.turn_primary hμ i j (a/2)).sub hμ hu
  apply sub_eq_zero.mp
  refine short_turn (turn hμ i j (a/4)) ?_ ?_
  · change turn hμ i j (a/4) (turn hμ i j (a/4) w) = -w
    rw [← turn_add hμ hij,show a/4+a/4 = a/2 by ring]
    unfold w
    rw [map_sub,← turn_add hμ hij,add_halves,hv,neg_sub]
  · exact (h w hw _ (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hb,Real.pi_lt_d2]) (norm_nonneg _))

theorem TurnBound.dyadic (h : TurnBound hμ hs d i j) (hij : i ≠ j)
    (hu : Primary hμ hs d u) (hv : turn hμ i j (π/4) u = u) (n : ℕ) :
    turn hμ i j (π/4/2^n) u = u := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ,← div_div]
    exact h.halve hij hu (by positivity)
      (div_le_self (by positivity) (one_le_pow₀ (by norm_num))) ih

theorem TurnBound.fixed_nonneg (h : TurnBound hμ hs d i j) (hij : i ≠ j)
    (hu : Primary hμ hs d u) (hv : turn hμ i j (π/4) u = u) (t : ℝ) (ht : 0 ≤ t) :
    turn hμ i j t u = u := by
  have hl : Tendsto (fun n : ℕ => π/4/2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hz := (hl.const_mul (71/10)).mul_const ‖u‖
  rw [mul_zero,zero_mul] at hz
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  refine le_antisymm (ge_of_tendsto hz (Eventually.of_forall fun n => ?_)) (norm_nonneg _)
  let a := π/4/2^n
  let k := ⌊t/a⌋₊
  have ha : 0 < a := by unfold a; positivity
  have hk : (k:ℝ)*a ≤ t := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg ht ha.le))
  have hx : t-(k:ℝ)*a ≤ a := by
    have he : t < ((k:ℝ)+1)*a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
    linarith only [he]
  have he : turn hμ i j t u = turn hμ i j (t-k*a) u := by
    have he := turn_add hμ hij (t-k*a) (k*a) u
    rw [sub_add_cancel,turn_fixed_nat hμ hij (h.dyadic hij hu hv n) k] at he
    exact he
  rw [he]
  exact (h u hu _ (sub_nonneg.mpr hk)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num)) (norm_nonneg _))

theorem TurnBound.fixed (h : TurnBound hμ hs d i j) (hij : i ≠ j)
    (hu : Primary hμ hs d u) (hv : turn hμ i j (π/4) u = u) (t : ℝ) :
    turn hμ i j t u = u := by
  rcases le_total 0 t with ht|ht
  · exact h.fixed_nonneg hij hu hv t ht
  simpa only [neg_neg] using
    turn_fixed_neg hμ hij (h.fixed_nonneg hij hu hv (-t) (neg_nonneg.mpr ht))

end UniqueCFT.Radial
end
