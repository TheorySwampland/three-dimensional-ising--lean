module

public import StressTensor.Contact.Band
import UniqueCFT.Lattice.BubbleFinal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The upper power 3/4 on the magnetic unit leaves a positive 1/4
gain in a test difference. Pairing the constant near leg with a second
shell retains at least one power of its physical radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open UniqueCFT.Report.Response QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (axialCorrelation)

variable {ν : CriticalState} {Z a D R ζ η : ℝ} {t l : ℕ}

structure Growth (ν : CriticalState) (a Z R D : ℝ) : Prop where
  mesh : 0 < a
  unit : 0 < Z
  constant : 0 < D
  radius : 1 ≤ R
  bound : ∀ t : ℕ, 0 < t → a*t ≤ R →
    (a*t)^(3/4 : ℝ) * (Z * arm ν t) ≤ D

theorem growth (ν : CriticalState) (hR : 1 ≤ R) :
    ∃ D : ℝ, 0 < D ∧ ∀ a Z : ℝ, 0 < a → 0 < Z → Z * arm ν ⌊1/a⌋₊ ≤ 2 →
      Growth ν a Z R D := by
  obtain ⟨_,γ,C,_,_,hγ,hC,h⟩ := UniqueCFT.TwoPoint.root_sliding_power ν
  have hRp := zero_lt_one.trans_le hR
  refine ⟨max (2*C) (R^(3/4:ℝ)*2),lt_max_of_lt_left (by positivity),?_⟩
  intro a Z ha hZ hZ'
  refine ⟨ha,hZ,lt_max_of_lt_left (by positivity),hR,?_⟩
  intro t ht htr
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hu := arm_pos ν t
  rcases le_total (a*t) 1 with he|he
  · have hs := (h t (1/a) ht' ((le_div_iff₀' ha).mpr he)).1
    rw [Nat.floor_natCast, show (t:ℝ)/(1/a)=a*t by rw [one_div,div_inv_eq_mul,mul_comm]] at hs
    have hb : (a*t)^γ * arm ν t ≤ C * arm ν ⌊1/a⌋₊ := by
      have h' := (le_div_iff₀ hu).mp hs
      rwa [mul_assoc,inv_mul_le_iff₀ hC] at h'
    refine le_trans ?_ (le_max_left ..)
    calc
      _ ≤ (a*t)^γ * (Z * arm ν t) := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge (by positivity) he hγ.le) (by positivity)
      _ = Z * ((a*t)^γ * arm ν t) := mul_left_comm ..
      _ ≤ Z * (C * arm ν ⌊1/a⌋₊) := mul_le_mul_of_nonneg_left hb hZ.le
      _ = Z * arm ν ⌊1/a⌋₊ * C := by ring
      _ ≤ 2*C := mul_le_mul_of_nonneg_right hZ' hC.le
  refine le_trans ?_ (le_max_right ..)
  have ht'' : ⌊1/a⌋₊ ≤ t := by
    have h' := Nat.floor_mono ((div_le_iff₀' ha).mpr he)
    simpa only [Nat.floor_natCast] using h'
  exact mul_le_mul (Real.rpow_le_rpow (by positivity) htr (by norm_num))
    ((mul_le_mul_of_nonneg_left (arm_anti ν ht'') hZ.le).trans hZ') (by positivity) (by positivity)

def amplitude (ν : CriticalState) (a Z : ℝ) (t : ℕ) := (a*t)^3 * (Z * arm ν t)

theorem amplitude_pos (ν : CriticalState) (ha : 0 < a) (hZ : 0 < Z) (ht : 0 < t) :
    0 < amplitude ν a Z t := by
  have := arm_pos ν t
  unfold amplitude
  positivity

theorem amplitude_multiple (ν : CriticalState) (ha : 0 < a) (hZ : 0 < Z)
    {b : ℕ} (hb : 0 < b) (t : ℕ) :
    amplitude ν a Z (b*t) ≤ (b:ℝ)^3 * amplitude ν a Z t := by
  unfold amplitude
  push_cast
  rw [← mul_assoc _ ((a * t)^3), ← mul_pow, mul_left_comm a]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (arm_anti ν (Nat.le_mul_of_pos_left _ hb)) hZ.le)
    (by positivity)

theorem Growth.amplitude_le (h : Growth ν a Z R D) (ht : 0 < t) (htr : a*t ≤ R) :
    amplitude ν a Z t ≤ R^3 * D := by
  have ha := h.mesh
  have hz := h.unit
  have hr := h.radius
  have hq := arm_pos ν t
  have hg := h.bound t ht htr
  have hcomp : (a*t)^3 ≤ R^3 * (a*t)^(3/4:ℝ) := by
    rcases le_total (a*t) 1 with h'|h'
    · refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hr))
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by positivity) h' (by norm_num)
    exact (pow_le_pow_left₀ (by positivity) htr 3).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h' (by norm_num)))
  unfold amplitude
  refine (mul_le_mul_of_nonneg_right hcomp (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hg (by positivity)

theorem Growth.variation (h : Growth ν a Z R D) (ht : 0 < t) (hu : a*t ≤ 1)
    (he : η ≤ 1/4) :
    a*t * (Z * arm ν t) ≤ D * (a*t)^η := by
  have ha := h.mesh
  have hz := h.unit
  have hq := arm_pos ν t
  have hcomp : a*t ≤ (a*t)^η * (a*t)^(3/4:ℝ) := by
    rw [← Real.rpow_add (by positivity)]
    exact (Real.rpow_one _).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge (by positivity) hu (by linarith))
  apply (mul_le_mul_of_nonneg_right hcomp (by positivity : 0 ≤ Z * arm ν t)).trans
  rw [mul_assoc,mul_comm D]
  exact mul_le_mul_of_nonneg_left (h.bound t ht (hu.trans h.radius)) (by positivity)

theorem Growth.pair (h : Growth ν a Z R D) (ht : 0 < t) (hl : t ≤ l)
    (hlr : a*l ≤ R) (hp : 0 < η) (he : η ≤ 1/4) (hz : η ≤ ζ) :
    ((t:ℝ)/l)^ζ * ((a*l)^3 * (Z * arm ν l)^2) ≤
      R^2 * D^2 * (a*t)^η * (a*l) := by
  have ha := h.mesh
  have hu := h.unit
  have hL := ht.trans_le hl
  have hq := arm_pos ν l
  have hr := h.radius
  have hratio : ((t:ℝ)/l)^ζ ≤ ((t:ℝ)/l)^η :=
    Real.rpow_le_rpow_of_exponent_ge (by positivity)
      ((div_le_one (by positivity : (0:ℝ) < l)).mpr (by exact_mod_cast hl)) hz
  have hcomp : (a*l)^3 ≤ R^2 * ((a*l)^η * (a*l) * ((a*l)^(3/4:ℝ))^2) := by
    rcases le_total (a*l) 1 with h'|h'
    · refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hr))
      rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_add_one (by positivity),
        ← Real.rpow_add (by positivity), ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by positivity) h' (by push_cast; linarith)
    have hlo := Real.one_le_rpow h' hp.le
    have hlo' := Real.one_le_rpow h' (by norm_num : (0:ℝ) ≤ 3/4)
    rw [show (a*l)^3 = (a*l)^2 * (a*l) by ring]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hlr 2)
      ((le_mul_of_one_le_left (by positivity) hlo).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlo'))) (by positivity) (by positivity)
  have hstep := pow_le_pow_left₀ (by positivity) (h.bound l hL hlr) 2
  have ht' : ((t:ℝ)/l)^η * (a*l)^η = (a*t)^η := by
    rw [← Real.mul_rpow (by positivity) (by positivity),show (t:ℝ)/l*(a*l)=a*t by field_simp]
  refine (mul_le_mul hratio (mul_le_mul_of_nonneg_right hcomp (sq_nonneg _))
    (by positivity) (by positivity)).trans ?_
  calc
    _ = R^2 * ((a*l)^(3/4:ℝ)*(Z * arm ν l))^2 * (a*t)^η * (a*l) := by
      rw [← ht']
      ring
    _ ≤ _ := by gcongr

end StressTensor.Contact
end
