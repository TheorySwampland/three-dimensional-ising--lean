module

public import StressTensor.Affine.Collision.Cell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Integrating the differentiated moment over spread labels is exactly
the sum over the original ordered tuples. No exclusion is made at
coincident sites. Negative signal coefficients are permitted. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT UniqueCFT.Lattice.Collision UniqueCFT.Mixing UniqueCFT.Contact
open IsingI.Harnack IsingI.BoxHit

open Observation.Collision Overlap MeasureTheory

private theorem rest_eq {X Ω : Type*} (S : Signals Ω X) (ω : Ω) {n : ℕ}
    (t : Fin n → X) (j : Fin n) :
    S.rest ω t {j} = ∏ i ∈ Finset.univ.erase j, S.ξ ω (t i) := by
  unfold Signals.rest
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [Finset.mem_singleton, ite_true, one_mul]
  exact Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1

private theorem derivative_table {I Ω : Type*} [Fintype Ω] (S : Signals Ω I)
    (q : Ω → ℝ) (v c : I → ℝ) (a b : Ω → EuclideanSpace ℝ I)
    (ha : ∀ ω i, a ω i = c i * S.ξ ω i)
    (hb : ∀ ω i, b ω i = c i * v i * S.delta ω i)
    (n : ℕ) (t : Fin n → I) :
    Norm.tangentMoment q a b n t =
      (∏ i, c (t i)) * ∑ j, v (t j) * ∑ ω, q ω * S.rawD ω t j := by
  unfold Norm.tangentMoment
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ω _ => ?_
  simp only [ha, hb, Signals.rawD, rest_eq, Finset.prod_mul_distrib]
  rw [← Finset.mul_prod_erase Finset.univ (fun i => c (t i)) (Finset.mem_univ j)]
  ring

variable {D : Finset Site} {s : ℕ} {ν : CriticalState} {o : Site} {b : Site → ℝ} {l Q : ℝ}

def coefficient (ν : CriticalState) (D : Finset Site) (b : Site → ℝ) (s : ℕ)
    (B : Finset ↥D) (i : ↥D) : ℝ :=
  if i ∈ B then b i.val / unit ν s else 0

theorem coefficient_sq (m : Spread.Data ν D b s o l Q) (i : ↥D) :
    coefficient ν D b s (Norm.patch D s l o) i ^ 2 =
      cellWeight m.μ (Spread.site D s) i.val := by
  rw [cellWeight, m.mass]
  simp only [coefficient, Norm.patch, Finset.mem_filter, Finset.mem_univ, i.property, true_and]
  split <;> simp

theorem coefficient_signal (ν : CriticalState) (D : Finset Site) (b : Site → ℝ) (s : ℕ)
    (B : Finset ↥D) (d : Fin 3) (ω : State D) (i : ↥D) :
    Norm.innerSignal D b B ω i = coefficient ν D b s B i *
      (signalData ν D s Subtype.val d).ξ ω i := by
  rw [Norm.innerSignal, select_apply, coefficient, signal_apply]
  split
  · simp only [signalData, field]
    rw [← mul_assoc, div_mul_cancel₀ _ (unit_pos ν s).ne']
  simp

theorem direction_apply (D : Finset Site) (b v : Site → ℝ)
    (d : Fin 3) (ω : State D) (i : ↥D) :
    direction D b (Norm.axis v d) 0 ω i =
      b i.val * (v i.val * (diff i.val (offset d) (read D ω) / 2)) := by
  change b i.val * change (Norm.axis v d) 0 (read D ω) i.val = _
  rw [change, Pi.zero_apply, zero_mul, add_zero, Finset.sum_eq_single d]
  · simp only [Norm.axis, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
      Ward.spinDifference, diff, offset]
    rfl
  · intro j _ hj
    simp [Norm.axis, Pi.single_eq_of_ne hj]
  simp

theorem coefficient_direction (ν : CriticalState) (D : Finset Site) (b v : Site → ℝ)
    (hs : 0 < (s : ℝ)) (B : Finset ↥D) (d : Fin 3) (ω : State D) (i : ↥D) :
    Norm.innerDirection D b B (Norm.axis v d) ω i = coefficient ν D b s B i *
      speed s Subtype.val v i * (signalData ν D s Subtype.val d).delta ω i := by
  rw [Norm.innerDirection, select_apply, coefficient, direction_apply]
  split
  · have h := unit_pos ν s
    simp only [speed, signalData, Lattice.Collision.slope]
    field_simp
    ring
  simp

variable {Y : Type*}

theorem tangent_eq (ν : CriticalState) (D : Finset Site) (b v : Site → ℝ)
    (hs : 0 < (s : ℝ)) (B : Finset ↥D) (d : Fin 3) (q : Y → State D → ℝ) (a : Y)
    (n : ℕ) (t : Fin n → ↥D) :
    Norm.tangentMoment (q a) (Norm.innerSignal D b B)
      (Norm.innerDirection D b B (Norm.axis v d)) n t =
      (∏ i, coefficient ν D b s B (t i)) *
        ∑ j, speed s Subtype.val v (t j) *
          ∑ ω, q a ω * (signalData ν D s Subtype.val d).rawD ω t j :=
  derivative_table _ _ _ _ _ _ (coefficient_signal ν D b s B d)
    (coefficient_direction ν D b v hs B d) n t

theorem tangent_sum (m : Spread.Data ν D b s o l Q)
    (hs : 0 < (s : ℝ)) (v : Site → ℝ) (d : Fin 3) (q : Y → State D → ℝ)
    (n : ℕ) (a : Y) :
    let B := Norm.patch D s l o
    let T := (signalData ν D s (Spread.site D s) d).terms q (speed s (Spread.site D s) v) n
    (∑ t : Fin n → ↥D, Norm.tangentMoment (q a) (Norm.innerSignal D b B)
      (Norm.innerDirection D b B (Norm.axis v d)) n t ^ 2) =
      ∫ x, (∑ i, T.v (x i) * T.D (a, x) i) ^ 2 ∂locations m.μ n := by
  let f (t : Fin n → ↥D) := (∑ j, speed s Subtype.val v (t j) *
    ∑ ω, q a ω * (signalData ν D s Subtype.val d).rawD ω t j) ^ 2
  dsimp only
  refine Eq.trans ?_ (sum_locations m.μ n f).symm
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [tangent_eq ν D b v hs, mul_pow, ← Finset.prod_pow]
  simp only [coefficient_sq m, f]

end StressTensor.Affine.Collision
end
