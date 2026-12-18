module

public import StressTensor.Contact.Scale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose all constants before taking the mesh to zero. The sole stress
estimate used here is the shell prediction bound. The signed exponent,
magnetic growth, and every magnetic norm are from the critical state. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open MeasureTheory UniqueCFT.Report.Response
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {ℓ : ℝ × ℝ} {m n k t : ℕ} {R M F : ℝ}

theorem FieldBound.mono {G : ℝ} (h : FieldBound ν k F) (he : F ≤ G) :
    FieldBound ν k G := by
  intro r hr S hs B hB w hw
  have := arm_pos ν r
  exact (h r hr S hs B hB w hw).mono (mul_le_mul_of_nonneg_right he (by positivity))

private theorem simultaneous (ν : CriticalState) (d : ℕ) :
    ∃ F > 0, ∀ k : ℕ, 0 < k → k ≤ d → FieldBound ν k F := by
  induction d with
  | zero => exact ⟨1,one_pos,fun k hk h => by omega⟩
  | succ d ih =>
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨B,_,hb⟩ := field_bound ν (Nat.succ_pos d)
    refine ⟨max A B,lt_max_of_lt_left hA,?_⟩
    intro k hk h
    rcases Nat.eq_or_lt_of_le h with e|e
    · subst k
      exact hb.mono (le_max_right ..)
    exact (ha k hk (Nat.le_of_lt_succ e)).mono (le_max_left ..)

/-- Quantitative prediction to the middle shell, with t = 1 allowed. -/
theorem half_prediction (hb : PredictionBound ν ℓ) (hM : 1 ≤ M) :
    ∃ P > 0, ∀ A : Tensor, (∀ i j, |A i j| ≤ M) → ∀ t : ℕ, 0 < t →
      Level ν (templatePrediction ν ℓ A (t/2)) 1 (P / (t:ℝ)^3) := by
  obtain ⟨C,hC,hb⟩ := hb
  have hm := zero_lt_one.trans_le hM
  refine ⟨3^3 * Real.sqrt C * M,by positivity,?_⟩
  intro A hA t ht
  have hp := prediction_support ν ℓ A (t/2) ht (by omega)
  refine ⟨⟨_,hp⟩,by positivity,?_⟩
  simp only [pow_one]
  have he : (t:ℝ) ≤ 3 * max 1 (↑(t/2):ℝ) := by
    exact_mod_cast (show t ≤ 3 * max 1 (t/2) by omega)
  have hq : (t:ℝ)/3 ≤ max 1 (↑(t/2):ℝ) := (div_le_iff₀' (by norm_num : (0:ℝ)<3)).mpr he
  apply (hb _ M hm.le _ hA).trans
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) hq 6)).trans_eq ?_
  rw [div_pow,div_pow,mul_pow,mul_pow,Real.sq_sqrt hC.le]
  field_simp

structure Control (ν : CriticalState) (ℓ : ℝ × ℝ) (m : ℕ) (R M : ℝ) where
  radius : 1 ≤ R
  constant : 1 ≤ M
  b : ℕ
  aspect : 2 ≤ b
  C : ℝ
  ζ : ℝ
  Cpos : 0 < C
  zeta : 0 < ζ
  signed : SignedNear ν b C ζ
  D : ℝ
  Dpos : 0 < D
  growth : ∀ a Z : ℝ, 0 < a → 0 < Z → Z * arm ν ⌊1/a⌋₊ ≤ 2 → Growth ν a Z R D
  P : ℝ
  Ppos : 0 < P
  predict : ∀ A : Tensor, (∀ i j, |A i j| ≤ M) → ∀ t : ℕ, 0 < t →
    Level ν (templatePrediction ν ℓ A (t/2)) 1 (P / (t:ℝ)^3)
  F : ℝ
  Fpos : 0 < F
  field : ∀ k : ℕ, 0 < k → k ≤ 4*(m+1) → FieldBound ν k F

theorem control (hb : PredictionBound ν ℓ) (m : ℕ) (hR : 1 ≤ R) (hM : 1 ≤ M) :
    Nonempty (Control ν ℓ m R M) := by
  obtain ⟨b,C,ζ,ha,hc,hz,hs⟩ := signed_near ν
  obtain ⟨D,hd,hg⟩ := growth ν hR
  obtain ⟨P,hp,hP⟩ := half_prediction hb hM
  obtain ⟨F,hf,hf'⟩ := simultaneous ν (4*(m+1))
  exact ⟨⟨hR,hM,b,ha,C,ζ,hc,hz,hs,D,hd,hg,P,hp,hP,F,hf,hf'⟩⟩

namespace Control

variable (c : Control ν ℓ m R M)

def exponent := min c.ζ (1/4:ℝ)
theorem exponent_pos : 0 < c.exponent := lt_min c.zeta (by norm_num)
theorem exponent_le : c.exponent ≤ 1/4 := min_le_right ..
theorem exponent_zeta : c.exponent ≤ c.ζ := min_le_left ..

def weight := c.F * M
theorem weight_pos : 0 < c.weight := mul_pos c.Fpos (zero_lt_one.trans_le c.constant)

def product (k : ℕ) := 1 + m * ((c.weight * (R^3 * c.D)) ^ (k*(m+1)))^2

theorem product_pos (k : ℕ) : 0 < c.product k := by unfold product; positivity

end Control

/-- All extra variables here can vary after the constants in Control
have been fixed. The outer radius n is measured in microscopic sites. -/
structure Sample {ν : CriticalState} {ℓ : ℝ × ℝ} {m : ℕ} {R M : ℝ}
    (c : Control ν ℓ m R M) (a Z : ℝ) (n : ℕ) (w : Fin m → Site → ℝ) (A : Tensor) : Prop where
  lower : 1 ≤ a*n
  upper : a*n ≤ R
  packet : Packet w a Z M
  matrix : ∀ i j, |A i j| ≤ M
  growth : Growth ν a Z R c.D

end StressTensor.Contact
end
