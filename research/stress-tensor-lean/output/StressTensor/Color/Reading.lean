module

public import StressTensor.Color.Gap
public import UniqueCFT.Field.TestWindow

/-! One magnetic leg in an exterior record, and the moment bounds
needed to turn the remaining legs into a single exterior record. -/

@[expose] public section
noncomputable section
namespace StressTensor.Color

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial UniqueCFT.Coupling

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {n : ℕ} {W : TemperedField → ℝ} {ρ : ℝ}

/-- A whole family of local point readings, tested against the exterior
of the ball of each center. -/
def Reads {μ : FieldLaw} (B : Point 2 → ℝ → Ambient μ) : Prop :=
  ∀ {ρ : ℝ} {f : RealTest}, 0 < ρ → HasCompactSupport ⇑f →
    ∀ G : TemperedField → ℝ, MemLp G 2 μ.toMeasure →
      (∀ z ∈ tsupport ⇑f, AEStronglyMeasurable[localField (outsideAt z ρ)] G μ.toMeasure) →
      (∫ ω, G ω * ω f ∂μ.toMeasure) = ∫ z, f z * ∫ ω, G ω * B z ρ ω ∂μ.toMeasure

/-- The two sphere states and any previously replaced magnetic slots
form a bounded product. -/
structure BoundedReading (μ : FieldLaw) (W : TemperedField → ℝ) : Prop where
  measurable : AEStronglyMeasurable W μ.toMeasure
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂μ.toMeasure, |W ω| ≤ C

theorem bounded_reading {X : Ambient μ} (hx : Bounded X) :
    BoundedReading μ (fun ω => X ω) := by
  obtain ⟨C, hC⟩ := hx
  exact ⟨Lp.aestronglyMeasurable X, |C|, abs_nonneg _,
    hC.mono fun _ hw => hw.trans (le_abs_self _)⟩

theorem BoundedReading.mul {Y : TemperedField → ℝ} (hw : BoundedReading μ W)
    (hy : BoundedReading μ Y) : BoundedReading μ (fun ω => W ω * Y ω) := by
  obtain ⟨C, hc, hC⟩ := hw.bound
  obtain ⟨D, hd, hD⟩ := hy.bound
  refine ⟨hw.measurable.mul hy.measurable, C * D, mul_nonneg hc hd, ?_⟩
  filter_upwards [hC, hD] with ω h h'
  rw [abs_mul]
  exact mul_le_mul h h' (abs_nonneg _) hc

theorem BoundedReading.memLp (h : BoundedReading μ W) : MemLp W 2 μ.toMeasure := by
  obtain ⟨C, _, hC⟩ := h.bound
  exact MemLp.of_bound h.measurable C (by simpa only [Real.norm_eq_abs] using hC)

theorem BoundedReading.with_tests (hw : BoundedReading μ W)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (f : Fin n → RealTest) :
    MemLp (fun ω => W ω * ∏ i, ω (f i)) 2 μ.toMeasure := by
  obtain ⟨C, _, hC⟩ := hw.bound
  have h := UniqueCFT.field_product_memLp hμ f
  refine h.of_le_mul (hw.measurable.mul h.aestronglyMeasurable) (c := C) ?_
  filter_upwards [hC] with ω hω
  rw [norm_mul, Real.norm_eq_abs (W ω)]
  exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)

def ExteriorAt (μ : FieldLaw) (W : TemperedField → ℝ) (f : Fin n → RealTest) (ρ : ℝ) : Prop :=
  ∀ i, ∀ z ∈ tsupport ⇑(f i),
    AEStronglyMeasurable[localField (outsideAt z ρ)] W μ.toMeasure

theorem ExteriorAt.tail_tests {f : Fin (n+1) → RealTest} (hw : ExteriorAt μ W f ρ)
    (hρ : 0 < ρ) (hc : ∀ i, HasCompactSupport ⇑(f i)) (hd : Spaced f ρ)
    (z : Point 2) (hz : z ∈ tsupport ⇑(f 0)) :
    AEStronglyMeasurable[localField (outsideAt z ρ)]
      (fun ω => W ω * ∏ i : Fin n, ω (f i.succ)) μ.toMeasure := by
  refine (hw 0 z hz).mul (Measurable.aestronglyMeasurable ?_)
  refine Finset.measurable_fun_prod _ fun i _ => measurable_eval (hc i.succ) ?_
  intro w h
  exact lt_of_lt_of_le (by linarith : ρ < 2 * ρ) (hd i.succ 0 (Fin.succ_ne_zero i) w h z hz)

theorem ExteriorAt.insert {f : Fin (n+1) → RealTest} (hw : ExteriorAt μ W f ρ)
    (hd : Spaced f ρ) {z : Point 2} (hz : z ∈ tsupport ⇑(f 0))
    {X : Ambient μ} (hx : X ∈ localSpace μ (insideAt z ρ)) :
    ExteriorAt μ (fun ω => W ω * X ω) (fun i : Fin n => f i.succ) ρ := by
  intro i w h
  exact (hw i.succ w h).mul (mem_lpMeas_iff_aestronglyMeasurable.mp
    (localSpace_mono μ (inside_far (hd 0 i.succ (Fin.succ_ne_zero i).symm z hz w h)) hx))

end StressTensor.Color
end
