module

public import StressTensor.Affine.Readout
public import StressTensor.Local.Screen.Limit
public import UniqueCFT.Lattice.Report.Response.PredictionBound
public import UniqueCFT.Observation.CellCovariance

/-! Fixed-ratio separation of the common observation cube from the
exterior probe. The uniform bound follows by taking the empty observation
in a signed spin-screen estimate. It applies to arbitrary signed tests. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Mixing (SpinLocal exists_bandCost_bound)
open UniqueCFT.Report.Response (size size_nonneg)
open StressTensor.Local.Screen
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open IsingI.Harnack (radius_triangle)
open scoped Topology

variable {ν : CriticalState} {K R : ℝ} {D T : Finset Site} {s : ℕ}
    {F G : SpinConfiguration → ℝ}

def Outside (R : ℝ) (T : Finset Site) := ∀ i ∈ T, 1/2 < ‖latticePoint R⁻¹ i‖

/-- Relative first-moment estimate. There is no positivity or parity
hypothesis on the tests inside or outside the chosen cube. -/
def Exterior (ν : CriticalState) (K R : ℝ) : Prop :=
  ∀ (T : Finset Site), Outside R T → ∀ F G : SpinConfiguration → ℝ,
    SpinLocal (outerBox R) F → SpinLocal T G →
      |∫ σ, F σ * G σ ∂ν.val.toMeasure| ≤ K * size ν F * size ν G

theorem outside_radius (hR : 0 < R) (hT : Outside R T) {i : Site} (hi : i ∈ T) :
    ⌊R/2⌋₊ ≤ latticeRadius i := by
  have h := hT i hi
  rw [Unit.norm_location hR] at h
  exact Nat.floor_le_of_le (by linarith only [(lt_div_iff₀ hR).mp h])

theorem cropped_subset (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M) (hm : (s:ℝ)*M ≤ R/16)
    {x : Site} (hx : x ∈ innerBox R) : translate x (domain s M) ⊆ outerBox R := by
  intro i hi
  have hp := mem_box_iff_latticeRadius_le.mp (mem_translate.mp hi)
  have hq := mem_box_iff_latticeRadius_le.mp hx
  have h := radius_triangle i x 0
  rw [sub_zero, sub_zero] at h
  refine mem_box_iff_latticeRadius_le.mpr
    ((h.trans (Nat.add_le_add hp hq)).trans (Nat.le_floor ?_))
  rw [Nat.cast_add]
  linarith only [Nat.floor_le (by positivity : 0 ≤ (s:ℝ)*M),
    Nat.floor_le (by positivity : 0 ≤ R/8), hm, hR]

theorem size_dominates (ν : CriticalState) (F : SpinConfiguration → ℝ) :
    |∫ σ, F σ ∂ν.val.toMeasure| ≤ size ν F := by
  simpa only [Real.norm_eq_abs,size] using
    norm_integral_le_integral_norm (μ := ν.val.toMeasure) F

theorem exists_exterior (ν : CriticalState) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ R : ℝ in atTop, Exterior ν K R := by
  obtain ⟨b,L,hb,hL,hcost⟩ := exists_bandCost_bound ν 1 (by decide)
  refine ⟨Real.exp L * L + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4*(b:ℝ))] with R hR T hT F G hF hG
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hp : 0 < R := by linarith
  let r := ⌊R/4⌋₊
  let t := ⌊R/2⌋₊
  have hr : b ≤ r := Nat.le_floor (by linarith)
  have ht : r+r ≤ t := by
    refine Nat.le_floor ?_
    rw [Nat.cast_add]
    linarith only [show (r:ℝ) ≤ R/4 from Nat.floor_le (by positivity)]
  have hu : r < t := by omega
  have hc : ∀ n y, cost ∅ 0 0 r t n y ≤ L :=
    fun n _ => hcost (box n) 0 r t (by omega) (by omega) _
  have hi (x : Site) (hx : x ∈ outerBox R) : latticeRadius (x-0) ≤ r := by
    rw [sub_zero]; exact mem_box_iff_latticeRadius_le.mp hx
  have ho (x : Site) (hx : x ∈ T) : t ≤ latticeRadius (x-0) := by
    rw [sub_zero]; exact outside_radius hp hT hx
  have he := signed_bound ∅ 0 ν hu hc hi ho 0 hF hG
  have hw : likelihood ∅ 0 0 = fun _ => (1:ℝ) := by
    funext σ
    have hz : rawSignal ∅ 0 σ = 0 := by ext i; exact False.elim (Finset.notMem_empty _ i.property)
    rw [likelihood, hz, UniqueCFT.Observation.Gaussian.kernel_zero]
  simp only [hw, mul_one, integral_const, probReal_univ, one_smul] at he
  have hu' := (residual_bounds ∅ 0 hu hc 0).2
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu' (Real.exp_pos L).le)
      (size_nonneg ν F)) (size_nonneg ν G)
  have hg := (abs_mul _ _).trans_le
    (mul_le_mul (size_dominates ν F) (size_dominates ν G) (abs_nonneg _) (size_nonneg _ _))
  have hm := abs_sub_abs_le_abs_sub (∫ σ, F σ * G σ ∂ν.val.toMeasure)
    ((∫ σ, F σ ∂ν.val.toMeasure) * (∫ σ, G σ ∂ν.val.toMeasure))
  change _ ≤ _ * size ν F * size ν G at he
  linarith only [he,hh,hg,hm]

end StressTensor.Affine
end
