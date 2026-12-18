module

public import StressTensor.Ward.Displacement
public import StressTensor.Affine.Signal
import NonzeroQFT.SelectionSupport
import NonzeroQFT.Magnetization

/-! The signal and variation of finitely many magnetic windows are exact
linear readings of the noisy spin coordinates and their directions.
No truncation is made on any lattice site touched by a magnetic test. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (rawMagnetization_apply_eq_tsum exists_box_of_hasCompactSupport)
open scoped RealInnerProductSpace

variable {m : ℕ} {f : Fin m → RealTest} {a : ℝ} {D : Finset Site} {b : Site → ℝ}

/-- A common finite data window for the magnetic observations. -/
def Covers (D : Finset Site) (a : ℝ) (f : Fin m → RealTest) : Prop :=
  ∀ i x, x ∉ D → f i (latticePoint a x) = 0

theorem exists_cover (ha : 0 < a) (hf : IsCompactFamily f) : ∃ D, Covers D a f := by
  choose n hn using fun i => exists_box_of_hasCompactSupport ha (hf i)
  refine ⟨Finset.univ.biUnion (fun i => box (n i)), ?_⟩
  exact fun i x hx => hn i x (fun h => hx (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩))

theorem Covers.mono (h : Covers D a f) {D' : Finset Site} (hs : D ⊆ D') :
    Covers D' a f :=
  fun i x hx => h i x fun he => hx (hs he)

/-- Convert a whitened report back to the prescribed magnetic units. -/
def probe (D : Finset Site) (b : Site → ℝ) (z : ℝ → NormalizationFactor) (a : ℝ)
    (g : RealTest) : Affine.Space D :=
  WithLp.toLp 2 fun x : ↥D => (z a : ℝ) * a ^ 3 * g (latticePoint a x.val) / b x.val

def latticeVelocity (a : ℝ) (v : Fin 3 → RealTest) (x : Site) : Point 2 :=
  fun d => v d (latticePoint a x) / a

def latticeGain (a w : ℝ) (v : Fin 3 → RealTest) (x : Site) : ℝ :=
  w / 3 * divergence v (latticePoint a x)

theorem probe_sum (hb : ∀ x ∈ D, b x ≠ 0) (z : ℝ → NormalizationFactor) (a : ℝ)
    (g : RealTest) (r : Site → ℝ) :
    ⟪probe D b z a g, (WithLp.toLp 2 fun x : ↥D => b x.val * r x.val : Affine.Space D)⟫ =
      (z a : ℝ) * ∑ x ∈ D, a ^ 3 * r x * g (latticePoint a x) := by
  rw [PiLp.inner_apply, ← Finset.sum_coe_sort D, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Real.inner_apply, probe, WithLp.ofLp_toLp]
  have hx := hb x.val x.property
  field_simp

theorem probe_signal (ha : 0 < a) (hD : Covers D a f) (hb : ∀ x ∈ D, b x ≠ 0)
    (z : ℝ → NormalizationFactor) (i : Fin m) (σ : SpinConfiguration) :
    ⟪probe D b z a (f i), Affine.rawSignal D b σ⟫ =
      (z a : ℝ) * rawMagnetization a σ (f i) := by
  have hmag : rawMagnetization a σ (f i) =
      ∑' x : Site, a ^ 3 * spinValue σ x * f i (latticePoint a x) :=
    rawMagnetization_apply_eq_tsum ha σ (f i)
  rw [hmag, tsum_eq_sum (s := D) (fun x hx => by rw [hD i x hx, mul_zero])]
  exact probe_sum hb z a (f i) (spinValue σ)

/-- The full spin-side source is paired with a finite signal without
dropping terms near the edge of the observation region. -/
theorem finite_action (hD : Covers D a f) (i : Fin m) (w : ℝ) (v : Fin 3 → RealTest)
    (σ : SpinConfiguration) :
    (∑ x ∈ D, a ^ 3 * Affine.change (latticeVelocity a v) (latticeGain a w v) σ x *
      f i (latticePoint a x)) = spinAction w a v (f i) σ := by
  have hsum (d : Fin 3) :
      (∑' x : Site, a ^ 3 * spinDifference a d σ x *
        (v d (latticePoint a x) * f i (latticePoint a x))) =
      ∑ x ∈ D, a ^ 3 * spinDifference a d σ x *
        (v d (latticePoint a x) * f i (latticePoint a x)) :=
    tsum_eq_sum (fun x hx => by rw [hD i x hx, mul_zero, mul_zero])
  unfold spinAction
  simp_rw [hsum]
  rw [Finset.sum_comm, tsum_eq_sum (s := D) (fun x hx => by
    rw [hD i x hx, mul_zero, mul_zero]), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Affine.change, latticeVelocity, latticeGain, mul_add, add_mul,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun d _ => ?_
    unfold spinDifference
    ring
  · ring

theorem probe_direction (hD : Covers D a f) (hb : ∀ x ∈ D, b x ≠ 0)
    (z : ℝ → NormalizationFactor) (i : Fin m) (w : ℝ) (v : Fin 3 → RealTest)
    (σ : SpinConfiguration) :
    ⟪probe D b z a (f i),
      Affine.rawDirection D b (latticeVelocity a v) (latticeGain a w v) σ⟫ =
      (z a : ℝ) * spinAction w a v (f i) σ := by
  rw [← finite_action hD i]
  exact probe_sum hb z a (f i) _

end StressTensor.Ward
end
