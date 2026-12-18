module

public import StressTensor.Contact.CoarsePair
public import StressTensor.Ward.Exterior
import StressTensor.Reflection.Translate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A neutral reading after integrating a single noise leg. The local
second moment is supplied directly, so the estimate is independent of
any stress calibration or exterior coefficient. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D UniqueCFT.Mixing
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Agreement
open StressTensor.Ward (Covers farWeight meshWeight far_reading)
open UniqueCFT.Transfer (shell)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {m n t : ℕ} {X : Finset Site} {F : Observable} {f : Fin m → RealTest}
    {H : Point 2 → Tensor} {a Z R L M B : ℝ} {x : Site} {w : Fin m → Site → ℝ}
    {A : Tensor} {o : Origin ν} {c : Control ν ℓ m R M}

/-- Select the magnetic constants without requiring a stress bound.
Here the optional tensor input of Control is the identically zero
observable; no lattice unit is selected for a stress limit. -/
theorem magnetic_control (ν : CriticalState) (m : ℕ) (hR : 1 ≤ R) (hM : 1 ≤ M) :
    Nonempty (Control ν 0 m R M) := by
  refine control ?_ m hR hM
  refine ⟨1,one_pos,fun s D _ A _ => ?_⟩
  have he (σ : SpinConfiguration) : contract (latticeTensor 0 σ 0) A = 0 := by
    simp [contract,latticeTensor]
  have hq : (∫ σ, (templatePrediction ν 0 A s σ)^2 ∂ν.val.toMeasure) = 0 := by
    unfold templatePrediction
    split
    · simp only [he,zero_pow (by decide : 2 ≠ 0),integral_zero]
    have hp := recordPrediction_local ν.val (box 1) (shell 0 s)
      (fun σ => contract (latticeTensor 0 σ 0) A)
    simp only [sq]
    rw [recordPrediction_pair ν.val ((template_cubic 0).local_contract A) hp]
    simp only [he,zero_mul,integral_zero]
  rw [hq]
  positivity

theorem packet_cover (hf : IsCompactFamily f) (R : ℝ) :
    ∃ L M : ℝ, R ≤ L ∧ TestBound (fun _ => 0) f L M := by
  have ht : IsTensorTest (fun _ => 0) :=
    ⟨HasCompactSupport.zero,fun _ => Matrix.isSymm_zero,fun _ _ => contDiff_const⟩
  obtain ⟨r,M,hw⟩ := test_bound ht hf
  exact ⟨max R r,M,le_max_left ..,hw.radius.trans (le_max_right ..),
    hw.constant,hw.tensor,hw.magnetic,hw.variation,fun _ _ => rfl,
    fun i y hy => hw.magnetic_zero i y ((le_max_right ..).trans_lt hy)⟩

theorem translated_pair (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (ha : 0 < a) (hw : TestBound H f R M) (hx : x ∈ physicalBox R a)
    (hc : Covers X a f) (hF : SpinLocal (box t) F) (I : Finset (Fin m)) :
    (∫ σ, shiftReading x F σ *
        (∏ j ∈ I, reading X (farWeight x t (meshWeight z a (f j))) σ) ∂ν.val.toMeasure) =
      paired ν F I (fun j => leg (translatedWeight z f a x j) t (outerSize R a)) := by
  have hg : SpinLocal (band t (outerSize R a))
      (fun σ => ∏ j ∈ I, leg (translatedWeight z f a x j) t (outerSize R a) σ) :=
    local_product fun _ _ => leg_local _ _ _
  rw [paired,← (hF.product hg).integral_translate ν x]
  apply integral_congr_ae
  exact Eventually.of_forall fun σ => by
    simp only [shiftReading,far_reading z hc,translated_leg z ha hw hx]

theorem Control.nearest_nonneg (c : Control ν ℓ m R M) : 0 ≤ c.nearestCost := by
  have := c.crowded_nonneg
  have := c.distant_nonneg
  have := zero_lt_one.trans_le c.radius
  unfold nearestCost
  positivity

def Origin.noiseCost (o : Origin ν) (c : Control ν ℓ m R M) (B : ℝ) :=
  B / (c.P * c.weight) * (o.attach c).nearestCost

theorem Origin.noise_nonneg (o : Origin ν) (c : Control ν ℓ m R M) (hB : 0 < B) :
    0 ≤ o.noiseCost c B :=
  mul_nonneg (div_nonneg hB.le (mul_pos c.Ppos c.weight_pos).le) (o.attach c).nearest_nonneg

theorem noise_pair (p : Sample (o.attach c) a Z n w A)
    (hF : SpinLocal (box t) F)
    (he : (∫ σ, F σ ∂ν.val.toMeasure) = 0 ∧ o.L F = 0) (hB : 0 < B)
    (hp : Level ν F 1 (B * amplitude ν a Z t)) (ht : 0 < t) (hu : a*t ≤ 1)
    (I : Finset (Fin m)) :
    |paired ν F I (fun j => leg (w j) t n)| ≤
      o.noiseCost c B * a^3 * ((t:ℝ)^3 * (a*t)^o.exponent) := by
  have h₁ := c.Ppos
  have h₂ := c.weight_pos
  let D := B * (t:ℝ)^3 / (c.P * c.weight)
  have hD : 0 < D := by unfold D; positivity
  have hh : Level ν F 1 (D * localCost (o.attach c) a Z t) := by
    refine hp.mono (le_of_eq ?_)
    change _ = D * (c.P / (t:ℝ)^3 * (c.weight * amplitude ν a Z t))
    unfold D
    field_simp
  have hg : Between w n t t (fun j => leg (w j) t n) :=
    fun _ => ⟨t,le_rfl,le_rfl,rfl⟩
  refine (paired_bound p hF he hD hh ht hu hg I).trans_eq ?_
  change D * (_ * (a^3 * (a*t)^o.exponent)) = _
  unfold D Origin.noiseCost
  ring

end StressTensor.Contact
end
