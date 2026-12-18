module

public import StressTensor.Agreement.Dyadic
public import StressTensor.Contact.Band
import StressTensor.Reflection.Translate
import Mathlib.Tactic.Linarith

/-! Move a physical test to a lattice center and retain one common
outer shell for all labels. The finite packet is exact, including the
zero-radius case of the innermost dyadic difference. -/

@[expose] public section
noncomputable section
namespace StressTensor.Agreement

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D UniqueCFT.Mixing
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Contact
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {m : ℕ} {H : Point 2 → Tensor} {f : Fin m → RealTest}
    {a R M : ℝ} {o : Site}

/-- The centered bound is uniform in the finite outer size within any
fixed physical interval and over all packets with the stated bounds. -/
def CenteredBound (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ) : Prop :=
  ∀ (m : ℕ) {L M : ℝ}, 1 ≤ L → 1 ≤ M →
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ),
    ∀ N : ℕ, 1 ≤ a * (N : ℝ) → a * (N : ℝ) ≤ L →
    ∀ w : Fin m → Site → ℝ, Packet w a (z a : ℝ) M →
    ∀ A : Tensor, (∀ i j, |A i j| ≤ M) →
    ∀ t : ℕ, 0 < t → a * t ≤ 1 →
      |centeredCut ν ℓ A w N (t/2) - centeredCut ν ℓ A w N t| ≤ C * a^3 * (a*t)^η

def translatedWeight (z : ℝ → NormalizationFactor) (f : Fin m → RealTest)
    (a : ℝ) (o : Site) (i : Fin m) (x : Site) : ℝ :=
  (z a : ℝ) * a^3 * f i (latticePoint a (x+o))

theorem translated_packet (z : ℝ → NormalizationFactor) (o : Site)
    (ha : 0 < a) (hw : TestBound H f R M) :
    Packet (translatedWeight z f a o) a (z a : ℝ) M := by
  have hp : 0 ≤ (z a : ℝ) * a^3 := mul_nonneg (z a).property.le (pow_nonneg ha.le _)
  refine ⟨ha, (z a).property, hw.constant, ?_, ?_⟩
  · intro i x
    rw [translatedWeight, abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (hw.magnetic i _) hp
  intro i x
  rw [translatedWeight, translatedWeight, zero_add, ← mul_sub, abs_mul, abs_of_nonneg hp,
    mul_assoc ((z a : ℝ) * a^3)]
  apply mul_le_mul_of_nonneg_left _ hp
  simpa only [UniqueCFT.Observation.site_distance ha, add_sub_cancel_right] using
    hw.variation i (latticePoint a (x+o)) (latticePoint a o)

/-- Include the full last sphere even when 2R/a is exactly integral. -/
def outerSize (R a : ℝ) : ℕ := ⌊2 * R / a⌋₊ + 1

theorem outerSize_bound (ha : 0 < a) (ha' : a ≤ 1) (hR : 1 ≤ R) :
    1 ≤ a * (outerSize R a : ℝ) ∧ a * (outerSize R a : ℝ) ≤ 2 * R + 1 := by
  have hp := zero_lt_one.trans_le hR
  have hl := (div_lt_iff₀' ha).mp (Nat.lt_floor_add_one (2*R/a))
  have hu := (le_div_iff₀' ha).mp (Nat.floor_le (by positivity : 0 ≤ 2*R/a))
  rw [outerSize, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith only [hl, hu, ha', hR]

theorem translated_support (ha : 0 < a) (hw : TestBound H f R M)
    (ho : o ∈ physicalBox R a) (i : Fin m) (x : Site)
    (h : f i (latticePoint a (x+o)) ≠ 0) : latticeRadius x < outerSize R a := by
  have h₁ : ‖latticePoint a (x+o)‖ ≤ R :=
    le_of_not_gt fun he => h (hw.magnetic_zero i _ he)
  have h₂ := norm_physicalBox ha (zero_le_one.trans hw.radius) ho
  have he := norm_sub_le (latticePoint a (x+o)) (latticePoint a o)
  rw [← dist_eq_norm, UniqueCFT.Observation.site_distance ha, add_sub_cancel_right] at he
  exact Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀' ha).mpr (by linarith only [he, h₁, h₂])))

theorem translated_leg (z : ℝ → NormalizationFactor) (ha : 0 < a) (hw : TestBound H f R M)
    (ho : o ∈ physicalBox R a) (i : Fin m) (s : ℕ) (σ : SpinConfiguration) :
    (∑' y, if s ≤ latticeRadius (y - o) then
      ((z a : ℝ) * a^3 * f i (latticePoint a y)) * spinValue σ y else 0) =
    leg (translatedWeight z f a o i) s (outerSize R a) (fun x => σ (x+o)) := by
  rw [← (Equiv.addRight o).tsum_eq, tsum_eq_sum (s := band s (outerSize R a))]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Equiv.coe_addRight, add_sub_cancel_right, ite_eq_left (mem_band.mp hx).1]
    rfl
  intro x hx
  rw [Equiv.coe_addRight, add_sub_cancel_right]
  split
  · rename_i h
    have hz : f i (latticePoint a (x+o)) = 0 := by
      by_contra he
      exact hx (mem_band.mpr ⟨h, translated_support ha hw ho i x he⟩)
    rw [hz, mul_zero, zero_mul]
  rfl

theorem raw_centered (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (ha : 0 < a) (hw : TestBound H f R M) (ho : o ∈ physicalBox R a) (s : ℕ) :
    rawCut ν z ℓ H f a o s =
      centeredCut ν ℓ (H (latticePoint a o)) (translatedWeight z f a o) (outerSize R a) s := by
  let w := translatedWeight z f a o
  have hl : SpinLocal (band s (outerSize R a))
      (fun σ => ∏ i, leg (w i) s (outerSize R a) σ) :=
    fun σ τ h => Finset.prod_congr rfl fun i _ => leg_local (w i) _ _ σ τ h
  have he := ((source_local ℓ (H (latticePoint a o))).product hl).integral_translate ν o
  change _ = ∫ σ, source ℓ (H (latticePoint a o)) σ *
    (∏ i, leg (w i) s (outerSize R a) σ) ∂ν.val.toMeasure
  rw [← he, rawCut]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  have hT : latticeTensor ℓ (fun y => σ (y + o)) 0 = latticeTensor ℓ σ o := by
    rw [← tensor_translate, zero_add]
  simp only [shiftReading, source, hT, translated_leg z ha hw ho, w]

/-- The centered estimate transfers to every stress site with constants
independent of the chosen center, cutoff and lattice spacing. -/
theorem dyadic_of_centered (hb : CenteredBound ν z ℓ) : DyadicBound ν z ℓ := by
  intro m f _ H _ R M hw
  have hR := hw.radius
  obtain ⟨C, η, hC, hη, h⟩ := hb m (L := 2 * R + 1) (by linarith) hw.constant
  refine ⟨C, η, hC, hη, ?_⟩
  have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  filter_upwards [self_mem_nhdsWithin, ht.eventually_le_const zero_lt_one, h]
    with a ha ha' h0 o ho t ht ht'
  obtain ⟨hl, hu⟩ := outerSize_bound ha ha' hR
  rw [raw_centered ν z ℓ ha hw ho, raw_centered ν z ℓ ha hw ho]
  exact h0 _ hl hu _ (translated_packet z o ha hw) _ (hw.tensor _) _ ht ht'

end StressTensor.Agreement
end
