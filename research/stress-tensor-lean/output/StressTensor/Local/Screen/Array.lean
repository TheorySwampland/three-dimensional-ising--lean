module

public import StressTensor.Local.Screen.Basic
public import UniqueCFT.Lattice.ExternalField.PairedInput
public import UniqueCFT.Lattice.Mirror.Cylinder

/-! The physical report lives on a fixed set D as the underlying free
box grows. Each coordinate of the report is read from its own site.
The data and the likelihood may have different amplitudes. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Screen

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Mixing UniqueCFT.Observation UniqueCFT.Overlap

variable (D : Finset Site) (b b' : Site → ℝ) (n : ℕ)

/-- Extend observations by zero to the ambient finite Ising system. -/
def sensor (i : ↥(box n)) : Affine.Space D :=
  if h : i.val ∈ D then EuclideanSpace.single (⟨i.val, h⟩ : ↥D) (b i.val) else 0

theorem sensor_apply (i : ↥(box n)) (j : ↥D) :
    sensor D b n i j = if j.val = i.val then b i.val else 0 := by
  by_cases h : i.val ∈ D
  · rw [sensor, dite_eq_left h]
    rw [show (EuclideanSpace.single (⟨i.val, h⟩ : ↥D) (b i.val)) j =
      if j = (⟨i.val, h⟩ : ↥D) then b i.val else 0 from PiLp.single_apply 2 ℝ _ _ _]
    simp only [Subtype.ext_iff]
  · have hne : j.val ≠ i.val := fun e => h (e ▸ j.property)
    rw [sensor, dite_eq_right h, ite_eq_right hne]
    rfl

theorem sensor_norm_sq (i : ↥(box n)) (h : i.val ∈ D) :
    ‖sensor D b n i‖ ^ 2 = (b i.val) ^ 2 := by
  rw [sensor, dite_eq_left h, PiLp.norm_single, Real.norm_eq_abs, sq_abs]

private theorem coordinate {i : ↥(box n)} {j : ↥D}
    (h : sensor D b n i j ≠ 0) : j.val = i.val :=
  by_contra fun hn => h (by rw [sensor_apply, ite_eq_right hn])

theorem separate : Gibbs.SeparateCells (sensor D b n) := by
  intro i j hij k
  by_cases h : sensor D b n i k = 0
  · exact Or.inl h
  · exact Or.inr (by_contra fun h' => hij (Subtype.ext
      ((coordinate D b n h).symm.trans (coordinate D b n h'))))

theorem touch {i j : ↥(box n)}
    (h : Gibbs.touches (sensor D b n) (sensor D b' n) i j) : i = j := by
  obtain ⟨_, hi, hj⟩ := h
  exact Subtype.ext ((coordinate D b n hi).symm.trans (coordinate D b' n hj))

theorem cell_range {ℓ : ℝ} (hℓ : 0 < ℓ) (z : ℝ) (_hz : 1 ≤ z) :
    Gibbs.CellRange (sensor D b n) (sensor D b' n) z (1 * (1 + z * (ℓ / ℓ))) := by
  intro i j hij k l hik hjl
  rw [← touch D b b' n hik, ← touch D b b' n hjl, div_self hℓ.ne', mul_one, one_mul]
  exact hij.trans (le_add_of_nonneg_left zero_le_one)

theorem paired {ℓ : ℝ} (hℓ : 0 < ℓ) :
    PairedInput (sensor D b n) (sensor D b' n) 1 ℓ ℓ :=
  PairedInput.of_coordinates (separate D b n) (separate D b' n)
    (cell_range D b b' n hℓ) (cell_range D b' b n hℓ)

theorem input_eq (h : D ⊆ box n) (σ : BoxConfig n) :
    inputSignal (sensor D b n) σ = Affine.rawSignal D b (extendSpin (box n) σ) := by
  ext j
  let π := PiLp.proj 2 (𝕜 := ℝ) (fun _ : ↥D => ℝ) j
  change π (∑ i : ↥(box n), Gibbs.spin id i σ • sensor D b n i) =
    b j.val * QFTModel.Ising3D.spinValue (extendSpin (box n) σ) j.val
  rw [map_sum, Finset.sum_eq_single_of_mem (⟨j.val, h j.property⟩ : ↥(box n)) (Finset.mem_univ _)]
  · rw [map_smul, smul_eq_mul, mul_comm]
    change sensor D b n (⟨j.val, h j.property⟩ : ↥(box n)) j * _ = _
    simp only [sensor_apply, ↓reduceIte, Gibbs.spin, id_eq,
      QFTModel.Ising3D.spinValue, extendSpin, dite_eq_left (h j.property)]
    rfl
  · intro i _ hi
    have hne : j.val ≠ i.val := fun e => hi (Subtype.ext e.symm)
    rw [map_smul, smul_eq_mul]
    change _ * sensor D b n i j = 0
    rw [sensor_apply, ite_eq_right hne, mul_zero]

end StressTensor.Local.Screen
end
