module

public import StressTensor.Affine.Move
public import StressTensor.Affine.Offset
public import StressTensor.Unit.Magnetic

/-! The physical window of one affine increment. Translation and
re-anchoring are finite equalities, before any spatial decay is used. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open scoped BigOperators
open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)

variable (ν : CriticalState) (D : Finset Site) (s : ℕ) (x : Site)

theorem centers_shift (j : Site) :
    j ∈ centers D s 0 ↔ j ∈ centers (translate x D) s x := by
  simp only [centers, Finset.mem_insert, Finset.mem_image, mem_translate, sub_zero]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y+x, by simpa using hy, by simp⟩
  rintro ⟨y, hy, rfl⟩
  exact ⟨y-x, hy, rfl⟩

def shiftLabel : Label D s 0 ≃ Label (translate x D) s x :=
  Equiv.subtypeEquiv (Equiv.refl Site) (centers_shift D s x)

theorem label_shift (i : ↥D) :
    shiftLabel D s x (label D s 0 i) = label (translate x D) s x (shiftIndex D x i) := by
  apply Subtype.ext
  change UniqueCFT.Report.Response.Block.owner s (i.val - 0) =
    UniqueCFT.Report.Response.Block.owner s (i.val + x - x)
  rw [sub_zero, add_sub_cancel_right]

theorem visible_shift (S : Finset (Label D s 0)) (w : Space (translate x D)) :
    select (visible D (label D s 0) S) (reindex (shiftIndex D x) w) 0 =
      reindex (shiftIndex D x) (select (visible (translate x D)
        (label (translate x D) s x) (S.map (shiftLabel D s x).toEmbedding)) w 0) := by
  apply select_reindex
  intro i
  simp only [visible, Finset.mem_filter, Finset.mem_univ, true_and, ← label_shift]
  simp

variable (A : Tensor)

/-- A single centered cell, with its affine velocity vanishing at x. -/
def anchored : SpinConfiguration → ℝ :=
  cell ν D (strength ν s) (velocity A x) 0 (label D s x) (origin D s x)

theorem anchored_local : SpinLocal D (anchored ν D s x A) :=
  cell_local _ _ _ _ _ _ _

theorem anchored_centered : (∫ σ, anchored ν D s x A σ ∂ν.val.toMeasure) = 0 :=
  cell_mean _ _ _ _ _ _ _

theorem anchored_shift : shiftReading x (anchored ν D s 0 A) =
    anchored ν (translate x D) s x A := by
  funext σ
  have hu : (fun i => velocity A 0 (i-x)) = velocity A x := by
    funext i
    simp only [velocity, sub_zero]
  have e := (shift_covariance ν (strength ν s) (velocity A 0) 0 D x).centered
    (label D s 0) (label (translate x D) s x) (shiftLabel D s x)
    (visible_shift D s x) (origin D s 0) σ
  rw [hu] at e
  exact e

theorem increment_shift (M : ℝ) :
    shiftReading x (affineIncrement ν s M A) = anchored ν (translate x (domain s M)) s x A :=
  anchored_shift ν (domain s M) s x A

theorem anchored_relabel {o : Site} (hs : 0 < s) (ho : o ∈ D)
    (j : Label D s o) (hj : center D s o j ∈ D) :
    cell ν D (strength ν s) (velocity A (center D s o j)) 0 (label D s o) j =
      anchored ν D s (center D s o j) A := by
  have h : Covariance ν D D (strength ν s) (strength ν s)
      (velocity A (center D s o j)) (velocity A (center D s o j))
      0 0 id (LinearIsometryEquiv.refl ℝ _) := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  funext σ
  unfold anchored
  rw [← reanchor_origin hs ho j hj]
  refine h.centered (label D s o) _ (reanchor hs ho j hj) ?_ j σ
  intro S w
  have he : visible D (label D s (center D s o j)) (S.map (reanchor hs ho j hj).toEmbedding) =
      visible D (label D s o) S := by
    ext i
    simp only [visible, Finset.mem_filter, Finset.mem_univ, true_and, ← reanchor_label hs ho j hj]
    simp
  rw [he]
  rfl

def innerBox (R : ℝ) := box ⌊R / 8⌋₊
def outerBox (R : ℝ) := box ⌊R / 4⌋₊

theorem inner_subset {R : ℝ} (hR : 0 < R) : innerBox R ⊆ outerBox R := by
  intro i hi
  exact mem_box_iff_latticeRadius_le.mpr
    ((mem_box_iff_latticeRadius_le.mp hi).trans (Nat.floor_mono (by linarith)))

theorem support_inner {R : ℝ} (hR : 0 < R) {ρ : RealTest}
    (hi : ∀ p ∈ tsupport (ρ : Point 2 → ℝ), ‖p‖ < 1 / 8)
    {i : Site} (hne : ρ (latticePoint R⁻¹ i) ≠ 0) : i ∈ innerBox R := by
  have hu := hi _ (subset_tsupport _ hne)
  rw [Unit.norm_location hR] at hu
  exact mem_box_iff_latticeRadius_le.mpr
    (Nat.le_floor (by linarith only [(div_lt_iff₀ hR).mp hu]))

variable {m : ℕ} (z : ℝ → NormalizationFactor) (ρ : RealTest) (f : Fin m → RealTest)

/-- This is the physical exterior probe in the normalization of the
magnetic limit witness. The cutoff M can be changed independently. -/
def X (A : Tensor) (R : ℝ) (s : ℕ) (M : ℝ) :=
  Unit.window ν z ρ f R (fixed ν s M A)

/-- Same grid, shifts, magnetic exterior and scaling for any choice of
the observation domain at each center. -/
def probe (R : ℝ) (s : ℕ) (G : SpinConfiguration → ℝ)
    (F : Site → SpinConfiguration → ℝ) :=
  (s : ℝ)^(-3 : ℝ) * ∑ i ∈ innerBox R, ρ (latticePoint R⁻¹ i) *
    ∫ σ, F i σ * G σ ∂ν.val.toMeasure

theorem X_eq {R : ℝ} (hR : 0 < R) (M : ℝ)
    (hi : ∀ p ∈ tsupport (ρ : Point 2 → ℝ), ‖p‖ < 1 / 8) :
    X ν z ρ f A R s M = probe ν ρ R s (Unit.magnetic z f R)
      (fun i => anchored ν (translate i (domain s M)) s i A) := by
  unfold X Unit.window probe
  have he : innerBox R ⊆ box ⌊R⌋₊ :=
    fun _ hh => mem_box_iff_latticeRadius_le.mpr
      ((mem_box_iff_latticeRadius_le.mp hh).trans (Nat.floor_mono (by linarith)))
  rw [← Finset.sum_subset he (fun i _ hn => by
    rw [not_ne_iff.mp (mt (support_inner hR hi) hn), zero_mul]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [← increment_shift]
  simp only [fixed, shiftReading, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  ring

/-- A common domain for comparing two grids. Both offsets and the
individual velocity origins are still present. -/
def full (A : Tensor) (R : ℝ) (s : ℕ) (G : SpinConfiguration → ℝ) :=
  probe ν ρ R s G (fun i => anchored ν (outerBox R) s i A)

theorem full_offset {R : ℝ} (hR : 0 < R) (hs : 0 < s)
    (G : SpinConfiguration → ℝ) :
    full ν ρ A R s G =
      𝔼 o : Offset s, ∑ j : Label (outerBox R) s o.val,
        let i := center (outerBox R) s o.val j
        if i ∈ innerBox R then ρ (latticePoint R⁻¹ i) *
          ∫ σ, anchored ν (outerBox R) s i A σ * G σ ∂ν.val.toMeasure
        else 0 :=
  (average_by_offset hs (inner_subset hR) (fun i => ρ (latticePoint R⁻¹ i) *
    ∫ σ, anchored ν (outerBox R) s i A σ * G σ ∂ν.val.toMeasure)).symm

theorem full_grid {R : ℝ} (hR : 0 < R) (hs : 0 < s)
    (hr : (s : ℝ) ≤ R / 4)
    (hi : ∀ p ∈ tsupport (ρ : Point 2 → ℝ), ‖p‖ < 1 / 8)
    (G : SpinConfiguration → ℝ) :
    full ν ρ A R s G =
      𝔼 o : Offset s, ∑ j : Label (outerBox R) s o.val,
        let i := center (outerBox R) s o.val j
        ρ (latticePoint R⁻¹ i) * ∫ σ,
          cell ν (outerBox R) (strength ν s) (velocity A i) 0
            (label (outerBox R) s o.val) j σ * G σ ∂ν.val.toMeasure := by
  have hoff (o : Offset s) : o.val ∈ outerBox R :=
    mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp
      (UniqueCFT.Report.Response.Block.cell_subset s o.property)).trans (Nat.le_floor hr))
  rw [full_offset ν s A ρ hR hs]
  simp only [Fintype.expect_eq_sum_div_card]
  refine congrArg (· / _) (Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun j _ => ?_)
  by_cases hj : center (outerBox R) s o.val j ∈ innerBox R
  · rw [ite_eq_left hj, anchored_relabel ν _ s A hs (hoff o) j (inner_subset hR hj)]
  rw [ite_eq_right hj, not_ne_iff.mp (mt (support_inner hR hi) hj), zero_mul]

end StressTensor.Affine
end
