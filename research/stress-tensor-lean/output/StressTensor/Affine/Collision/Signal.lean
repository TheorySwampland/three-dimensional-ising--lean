module

public import StressTensor.Affine.Collision.Environment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The lattice step is one. We retain the magnetic library's factor
`R/4` and use twice the physical velocity in the transport sum. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT UniqueCFT.Lattice.Collision UniqueCFT.Mixing UniqueCFT.Contact
open IsingI.Harnack IsingI.BoxHit

open Observation.Collision Entropy

variable {D : Finset Site} {ν : CriticalState} {o : Site} {s : ℕ} {X Y : Type*}

def offset (d : Fin 3) : Site := Pi.single d 1

theorem offset_le (d : Fin 3) : latticeRadius (offset d) ≤ 2 := by
  refine Finset.sup_le fun j _ => ?_
  by_cases h : j = d <;> simp [offset, h]

def signalData (ν : CriticalState) (D : Finset Site) (s : ℕ) (p : X → Site) (d : Fin 3) :
    Signals (State D) X where
  ξ := field ν D s p
  delta ω x := slope ν s * diff (p x) (offset d) (read D ω)
  pair x y := slope ν s * unit ν s * mean ν (p x) (p y) (offset d)

theorem signal_skew (ν : CriticalState) (D : Finset Site) (s : ℕ) (p : X → Site) (d : Fin 3)
    (x y : X) :
    (signalData ν D s p d).pair x y = -(signalData ν D s p d).pair y x := by
  simp only [signalData]
  rw [mean_skew, mul_neg]

theorem signal_pair (ν : CriticalState) (D : Finset Site) (s : ℕ) (p : X → Site) (d : Fin 3)
    (x y : X) :
    (signalData ν D s p d).centeredPair x y = fun ω =>
      slope ν s * unit ν s * residual ν (p x) (p y) (offset d) (read D ω) := by
  funext ω
  simp only [Signals.centeredPair, signalData, field, residual, product]
  ring

theorem read_spin {i : Site} (hi : i ∈ stencil D) (σ : SpinConfiguration) :
    spinValue (read D (readPattern (stencil D) σ)) i = spinValue σ i := by
  simp only [spinValue, read_mem _ hi, readPattern]

theorem read_diff {i : Site} (hi : i ∈ D) (d : Fin 3) (σ : SpinConfiguration) :
    diff i (offset d) (read D (readPattern (stencil D) σ)) = diff i (offset d) σ := by
  exact congrArg₂ (· - ·) (read_spin (plus_mem D hi d) σ) (read_spin (minus_mem D hi d) σ)

theorem read_product {i j : Site} (hi : i ∈ D) (hj : j ∈ D) (d : Fin 3) (σ : SpinConfiguration) :
    product i j (offset d) (read D (readPattern (stencil D) σ)) = product i j (offset d) σ := by
  rw [product, read_diff hi d, read_spin (mem_stencil D hj)]
  rfl

theorem read_residual (ν : CriticalState) {i j : Site} (hi : i ∈ D) (hj : j ∈ D)
    (d : Fin 3) (σ : SpinConfiguration) :
    residual ν i j (offset d) (read D (readPattern (stencil D) σ)) = residual ν i j (offset d) σ := by
  rw [residual, read_product hi hj d]
  rfl

variable [PseudoMetricSpace X] {g : Geometry} {z : Fin 3 → X}

theorem signal_centered (ν : CriticalState) (D : Finset Site) (s : ℕ) (p : X → Site)
    (d : Fin 3) (h : g.isolated z 0 1) :
    (signalData ν D s p d).triple g z = fun ω =>
      slope ν s * unit ν s ^ 2 * (residual ν (p (z 0)) (p (z 1)) (offset d) (read D ω) *
        spinValue (read D ω) (p (z 2))) := by
  funext ω
  rw [Signals.triple, ite_eq_left h, signal_pair]
  simp only [signalData, field]
  ring

theorem signal_raw (ν : CriticalState) (D : Finset Site) (s : ℕ) (p : X → Site)
    (d : Fin 3) (h : ¬g.isolated z 0 1) :
    (signalData ν D s p d).triple g z = fun ω =>
      slope ν s * unit ν s ^ 2 * (product (p (z 0)) (p (z 1)) (offset d) (read D ω) *
        spinValue (read D ω) (p (z 2))) := by
  funext ω
  rw [Signals.triple, ite_eq_right h]
  simp only [signalData, field, product]
  ring

private theorem scale_prediction {f : State D → ℝ} {x : X} {r a M M' : ℝ}
    {p : Y → State D → ℝ} {ξ : State D → X → ℝ}
    (h : Prediction p ξ x r f M) (ha : 0 ≤ a) (hm : a * M ≤ M') :
    Prediction p ξ x r (fun ω => a * f ω) M' :=
  (h.const_mul a).mono le_rfl (by rwa [abs_of_nonneg ha])

namespace Tool

variable {p : X → Site} {x y : X} {L γ l a c f gap : ℝ} {t r m R T : ℕ}
    (u : Tool ν) (q : Calibration ν γ L) (d : Fin 3)

omit [PseudoMetricSpace X] in
theorem reference_signal (hp : Inner (p x) (p y) t r) (ht : Fits L s a t) :
    |(signalData ν D s p d).pair x y| ≤ u.costConstant q * (a ^ (-1 : ℝ) * a ^ (-2 * γ)) := by
  have hR := (Nat.cast_pos.mpr ht.pos : (0 : ℝ) < t).trans_le ht.below
  have hn := mul_pos (slope_pos ν hR) (unit_pos ν s)
  simp only [signalData, abs_mul, abs_of_pos (slope_pos ν hR), abs_of_pos (unit_pos ν s)]
  refine (mul_le_mul_of_nonneg_left (u.reference_bound hp (offset_le d)) hn.le).trans
    ((u.normalized_reference q ht).trans ?_)
  have ha := ht.width
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)

variable [MeasurableSpace Y] {b : Site → ℝ} {U : Y → Space D} {w : Y → State D → ℝ}
    (hw : Reweight ν D b s l o U w) (hin : ∀ x, p x ∈ D)
include hw hin

theorem single_signal (hc : Clear s l o p x gap (shell t)) (ht : Fits L s a t)
    (hsmall : t = 1 ∨ 4 ≤ t) :
    Prediction (weights ν D b s l o U w) (field ν D s p) x gap
      (fun ω => (signalData ν D s p d).delta ω x) (u.costConstant q * a ^ (-1 - γ)) := by
  have hR := (Nat.cast_pos.mpr ht.pos : (0 : ℝ) < t).trans_le ht.below
  refine scale_prediction (hw.predict hc (read_diff (hin x) d) (u.diff_bound hsmall (offset_le d)))
    (slope_pos ν hR).le ((u.normalized_step q ht).trans ?_)
  exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
    (Real.rpow_nonneg ht.width.le _)

theorem pair_signal (hc : Clear s l o p x gap (shell m))
    (hp : EvenRule u.b (p x) (p y) t r m) (ht : Fits L s a t) (hm : Fits L s c m)
    (htr : t ≤ r) (hr : (r : ℝ) ≤ L * t) :
    Prediction (weights ν D b s l o U w) (field ν D s p) x gap
      ((signalData ν D s p d).centeredPair x y)
      (u.costConstant q * (a ^ (-1 : ℝ) * c ^ (-2 * γ))) := by
  have hR := (Nat.cast_pos.mpr ht.pos : (0 : ℝ) < t).trans_le ht.below
  rw [signal_pair]
  refine scale_prediction (hw.predict hc (read_residual ν (hin x) (hin y) d)
    (u.residual_bound hp (offset_le d))) (mul_pos (slope_pos ν hR) (unit_pos ν s)).le
      ((u.normalized_pair q ht hm htr hr).trans ?_)
  have ha := ht.width
  have hd := hm.width
  exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)

theorem centered_signal (hi : g.isolated z 0 1) (hc : Clear s l o p (z 0) gap (shell T))
    (hp : (t = 1 ∧ r = 1 ∧ m = 1 ∧ R = 1 ∧ T = 1) ∨
      CenteredRule u.b (p (z 0)) (p (z 1)) (p (z 2)) t r m R T)
    (ht : Fits L s a t) (hm : Fits L s c m) (hT : Fits L s f T)
    (htr : t ≤ r) (hr : (r : ℝ) ≤ L * t) (hmR : m ≤ R) (hR : (R : ℝ) ≤ L * m) :
    Prediction (weights ν D b s l o U w) (field ν D s p) (z 0) gap
      ((signalData ν D s p d).triple g z)
      (u.costConstant q * (a ^ (-1 : ℝ) * c ^ (-2 * γ) * f ^ (-γ))) := by
  have hs := (Nat.cast_pos.mpr ht.pos : (0 : ℝ) < t).trans_le ht.below
  rw [signal_centered _ _ _ _ _ hi]
  refine scale_prediction (hw.predict hc ?_ (u.centered_bound hp (offset_le d)))
    (mul_nonneg (slope_pos ν hs).le (sq_nonneg _))
    ((u.normalized_centered q ht hm hT htr hr hmR hR).trans ?_)
  · intro σ
    simp only [read_residual ν (hin (z 0)) (hin (z 1)) d, read_spin (mem_stencil D (hin (z 2)))]
  have ha := ht.width
  have hd := hm.width
  have hf := hT.width
  exact mul_le_mul_of_nonneg_right
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (by positivity)

theorem raw_signal (hi : ¬g.isolated z 0 1) (hc : Clear s l o p (z 0) gap (shell T))
    (hp : (t = 1 ∧ m = 1 ∧ R = 1 ∧ T = 1) ∨
      RawRule u.b (p (z 0)) (p (z 1)) (p (z 2)) t m R T)
    (ht : Fits L s a t) (hm : Fits L s c m) (hT : Fits L s f T)
    (htR : t ≤ R) (hR : (R : ℝ) ≤ L * t) :
    Prediction (weights ν D b s l o U w) (field ν D s p) (z 0) gap
      ((signalData ν D s p d).triple g z)
      (u.costConstant q * (a ^ (-1 : ℝ) * c ^ (-2 * γ) * f ^ (-γ))) := by
  have hs := (Nat.cast_pos.mpr ht.pos : (0 : ℝ) < t).trans_le ht.below
  rw [signal_raw _ _ _ _ _ hi]
  refine scale_prediction (hw.predict hc ?_ (u.raw_bound hp (offset_le d)))
    (mul_nonneg (slope_pos ν hs).le (sq_nonneg _))
    ((u.normalized_raw q ht hm hT htR hR).trans ?_)
  · intro σ
    simp only [read_product (hin (z 0)) (hin (z 1)) d, read_spin (mem_stencil D (hin (z 2)))]
  have ha := ht.width
  have hd := hm.width
  have hf := hT.width
  exact mul_le_mul_of_nonneg_right
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) (by positivity)

end Tool
end StressTensor.Affine.Collision
end
