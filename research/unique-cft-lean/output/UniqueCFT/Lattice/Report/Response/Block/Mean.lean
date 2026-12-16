module

public import UniqueCFT.Lattice.Report.Response.Block.Sample
public import UniqueCFT.Lattice.Sharp.WindowMoment
import IsingI.Harnack.Cut
import NonGaussianQFT.Fourier.Energy
import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Scale.Ratio
import NonzeroQFT.AtlasUpperCubeGeometry
import NonzeroQFT.FreeSpin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A single unweighted cell has unit magnetic coefficient. Its second
moment, and the second moments of arbitrary bounded weights in a cube,
are controlled by the axial correlation at that scale. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response.Block

open MeasureTheory Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.Harnack (radius_triangle radius_symm)
open Seam (cell mem_cell)

variable {ν : CriticalState} {L : Functional} {s : ℕ} {K B : ℝ}
    {T : Finset Site} {w : Site → ℝ}

theorem cell_card (s : ℕ) : (cell s 0).card = s^3 := by
  let lo : ℤ := -((s : ℤ)/2)
  let hi : ℤ := s + lo
  have he : cell s 0 = Fintype.piFinset fun _ : Fin 3 => Finset.Ico lo hi := by
    ext x
    simp only [mem_cell,smul_zero,sub_zero,Fintype.mem_piFinset,Finset.mem_Ico]
    apply forall_congr'
    intro i
    unfold hi lo
    omega
  have hc : (Finset.Ico lo hi).card = s := by
    rw [Int.card_Ico]
    unfold hi
    omega
  simp [he,hc]

theorem cell_subset (s : ℕ) : cell s 0 ⊆ box s := by
  intro x hx
  have h := Seam.cell_radius hx
  rw [smul_zero,sub_zero] at h
  exact mem_box_iff_latticeRadius_le.mpr (by omega)

theorem row_susceptibility (ν : CriticalState) (hT : T ⊆ box s) {i : Site} (hi : i ∈ T) :
    ∑ j ∈ T, spinCorrelation ν (j-i) ≤ boxSusceptibility ν (2*s) := by
  rw [← Finset.sum_image (f := spinCorrelation ν) (g := fun j => j-i)
    (s := T) (by intro x _ y _ he; simpa using he)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => ν.spinCorrelation_nonneg j
  intro z hz
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
  have ht := radius_triangle j 0 i
  rw [radius_symm 0 i,sub_zero,sub_zero] at ht
  exact mem_box_iff_latticeRadius_le.mpr (ht.trans
    ((Nat.add_le_add (mem_box_iff_latticeRadius_le.mp (hT hj))
      (mem_box_iff_latticeRadius_le.mp (hT hi))).trans_eq (two_mul _).symm))

/-- Uniform second moment estimate including terms of either sign. -/
def WindowBound (ν : CriticalState) (K : ℝ) : Prop :=
  ∀ s : ℕ, 0 < s → ∀ T ⊆ box s, ∀ B : ℝ, 0 ≤ B → ∀ w : Site → ℝ,
    (∀ i ∈ T, |w i| ≤ B) →
      (∫ σ, (∑ i ∈ T, w i * spinValue σ i)^2 ∂ν.val.toMeasure) ≤
        K * B^2 * (s : ℝ)^6 * axialCorrelation ν s

theorem exists_window_bound (ν : CriticalState) : ∃ K > 0, WindowBound ν K := by
  obtain ⟨A,hA,ha⟩ := ν.hasEnergyBound.exists_susceptibility_le_axial ν.selectionMMS
  refine ⟨216*A,by positivity,?_⟩
  intro s hs T hT B hB w hw
  have hv := axial_pos ν s
  have hu : boxSusceptibility ν (2*s) ≤ A * (2*(s : ℝ))^3 * axialCorrelation ν s := by
    have hh := ha (2*s) (by omega)
    rw [Nat.cast_mul,Nat.cast_ofNat] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (ν.axial_antitone (by omega)) (by positivity))
  refine (Sharp.spin_sum_square ν T w).trans_le ?_
  calc
    _ ≤ ∑ _i ∈ T, B^2 * (A * (2*(s:ℝ))^3 * axialCorrelation ν s) := by
      refine Finset.sum_le_sum fun i hi => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        ((row_susceptibility ν hT hi).trans hu) (sq_nonneg B))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (ν.spinCorrelation_nonneg _)
      apply (le_abs_self _).trans
      rw [abs_mul,sq]
      exact mul_le_mul (hw i hi) (hw j hj) (abs_nonneg _) hB
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (card_bound hs hT) (by positivity :
        0 ≤ B^2 * (A * (2*(s:ℝ))^3 * axialCorrelation ν s))).trans_eq (by ring)

def cellMean (s : ℕ) (σ : SpinConfiguration) :=
  ((s : ℝ)^3)⁻¹ * ∑ i ∈ cell s 0, spinValue σ i

theorem mean_local (s : ℕ) : SpinLocal (box s) (cellMean s) := by
  intro σ τ h
  unfold cellMean
  apply congrArg (((s:ℝ)^3)⁻¹ * ·)
  exact Finset.sum_congr rfl fun i hi => by simp [spinValue,h i (cell_subset s hi)]

theorem mean_centered (ν : CriticalState) (s : ℕ) :
    (∫ σ, cellMean s σ ∂ν.val.toMeasure) = 0 := by
  unfold cellMean
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => (spin_local i).integrable ν.val)]
  simp only [ν.integral_spinValue,Finset.sum_const_zero,mul_zero]

theorem mean_unit (h : Magnetic ν L K) (hs : 0 < s) : L (cellMean s) = 1 := by
  have he : cellMean s = ((s:ℝ)^3)⁻¹ •
      ∑ i ∈ cell s 0, (fun σ => spinValue σ i) := by
    funext σ
    simp only [cellMean,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  rw [he,map_smul,map_sum]
  simp only [h.spin,Finset.sum_const,nsmul_eq_mul,cell_card,Nat.cast_pow,
    mul_one,smul_eq_mul,inv_mul_cancel₀ (by positivity : (s : ℝ)^3 ≠ 0)]

theorem mean_second (h : WindowBound ν K) (hs : 0 < s) :
    (∫ σ, (cellMean s σ)^2 ∂ν.val.toMeasure) ≤ K * axialCorrelation ν s := by
  have hb := h s hs _ (cell_subset s) 1 zero_le_one (fun _ => 1) (by simp)
  simp only [one_mul,one_pow,mul_one] at hb
  unfold cellMean
  simp only [mul_pow,integral_const_mul,inv_pow,← pow_mul]
  rw [inv_mul_le_iff₀ (by positivity)]
  exact hb.trans_eq (by ring)

end UniqueCFT.Report.Response.Block
end
