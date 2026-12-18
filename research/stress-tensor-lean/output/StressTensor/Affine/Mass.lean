module

public import StressTensor.Affine.Jensen
public import StressTensor.Affine.Truncate
public import StressTensor.Affine.Norm.Interface
public import StressTensor.Affine.Partition.Velocity
public import UniqueCFT.Observation.Entropy.Parameter

/-! The one-cell bound on a fixed-radius patch only needs a coarse
global score bound. The remaining radii can then be reached in a
single crop with exponent zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Observation (L2Bound integral_abs_le_of_sq averageIncrement Priority
  cellIncrement averageIncrement_eq_smul_sum finiteLaw_probability)
open UniqueCFT.Overlap (varianceScale varianceScale_pos)
open UniqueCFT.Entropy (readPattern)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le latticeRadius latticeRadius_eq_zero)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate translate_zero)

variable {ν : CriticalState} {A : Tensor} {B d : ℝ}

/-- A root mean square version of the single-center crop. -/
def CropMoment (ν : CriticalState) (A : Tensor) : Prop :=
  ∀ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s : ℕ in atTop, Odd s →
    ∀ (R M : ℝ), 4 ≤ M → (s:ℝ)*M ≤ R/16 → ∀ x ∈ innerBox R,
      L2Bound ν.val.toMeasure (fun σ => anchored ν (outerBox R) s x A σ -
        cropped ν s M A x σ) (B * M ^ (-(N:ℝ)))

theorem CropMoment.crop (hc : CropMoment ν A) : CropBound ν A := by
  intro N
  obtain ⟨B,hB,hb⟩ := hc N
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with s hs ho R M hM hm x hx
  have hi := hs ho R M hM hm x hx
  exact integral_abs_le_of_sq hi.memLp hi.nonneg hi.integral_le

theorem center_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} (h : L2Bound μ F B) :
    L2Bound μ (fun x => F x - ∫ y, F y ∂μ) B := by
  refine L2Bound.of_integral_le (h.memLp.sub (memLp_const _)) h.nonneg ?_
  rw [← variance_eq_integral h.memLp.aemeasurable, variance_eq_sub h.memLp]
  exact (sub_le_self _ (sq_nonneg _)).trans h.integral_le

theorem average_bound {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {μ : Measure Ω} {F : Finset ι → Ω → ℝ} (i : ι)
    (h : ∀ P, i ∉ P → L2Bound μ (cellIncrement F i P) B) :
    L2Bound μ (averageIncrement F i) B := by
  have he := L2Bound.sum (Γ := μ) (Finset.univ : Finset (Priority ι))
    (X := fun π => cellIncrement F i (π.predecessors i)) (e := fun _ => B)
    (fun π _ => h _ (π.notMem_predecessors i))
  have hcard : 0 < (Fintype.card (Priority ι) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨Fintype.equivFin ι⟩)
  have hm := he.const_mul (Fintype.card (Priority ι) : ℝ)⁻¹
  rw [abs_of_pos (inv_pos.mpr hcard), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ hcard.ne'] at hm
  rw [averageIncrement_eq_smul_sum]
  exact hm.congr (.of_forall fun x => by rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply])

theorem cell_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Finset Site} {b : Site → ℝ} {u : Site → Point 2} {γ : Site → ℝ}
    (p : ↥D → ι) (i : ι)
    (h : ∀ T : Finset ↥D, L2Bound
      (Local.reportLaw (prior ν D) (fun ω => select T (signal D b ω) 0))
      (score ν D b u γ) B) :
    L2Bound ν.val.toMeasure (cell ν D b u γ p i) (B+B) := by
  let := finiteLaw_probability (prior_nonneg ν D) (prior_total ν D)
  have hm (P : Finset ι) :
      L2Bound ν.val.toMeasure (meanScore ν D b u γ (visible D p P)) B := by
    have hv := (h (visible D p P)).comp (Y_preserving ν D b p P)
    have hw := noiseMean_bound (Γ := Ward.noise D) hv
    refine spin_bound (meanScore_local _ _ _ _ _ _) hw ?_
    exact fun σ => meanScore_sample _ _ _ _ _ _ σ
  exact center_bound (average_bound (F := fun P => meanScore ν D b u γ (visible D p P)) i
    (fun P _ => (hm (insert i P)).sub (hm P)))

theorem mass_small (hd : 1 ≤ d) (h : Norm.GlobalBound ν d) (A : Tensor) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ s : ℕ in atTop, Odd s → ∀ M : ℝ, 4 ≤ M → M ≤ 16 →
      L2Bound ν.val.toMeasure (affineIncrement ν s M A) K := by
  obtain ⟨C,hC,hg⟩ := h
  obtain ⟨B,hB,hb⟩ := Partition.tensor_bound A
  let U := C*16^3*(6*B*16)
  refine ⟨U+U, by unfold U; positivity, ?_⟩
  filter_upwards [hg] with s hs ho M hM hm
  have hp : 0 < (s:ℝ) := by exact_mod_cast ho.pos
  have hv := Partition.velocity_local hB hb hp.le (by norm_num : (1:ℝ) ≤ 16) 0
  have hu (i : Site) (hi : i ∈ domain s M) : (latticeRadius (i-0):ℝ) ≤ 16 * s := by
    rw [sub_zero]
    have hw := (Nat.cast_le (α := ℝ)).mpr (mem_box_iff_latticeRadius_le.mp hi)
    exact (hw.trans (Nat.floor_le (by positivity : 0 ≤ (s:ℝ)*M))).trans
      ((mul_le_mul_of_nonneg_left hm hp.le).trans_eq (mul_comm _ _))
  have hm' (i : Site) : (strength ν s i)^2 ≤ d / varianceScale ν s :=
    (UniqueCFT.Sharp.amplitude_sq ν hp).trans_le
      (div_le_div_of_nonneg_right hd (varianceScale_pos ν hp).le)
  apply cell_bound
  intro T
  exact hs 16 (by norm_num) 0 (domain s M) hu _ hm' T _ (by positivity) _ hv.1
    (fun i j _ _ => hv.2 i j)

theorem CropMoment.mass (hc : CropMoment ν A)
    (hd : 1 ≤ d) (h : Norm.GlobalBound ν d) : MassBound ν A := by
  obtain ⟨B,hB,hb⟩ := hc 0
  obtain ⟨K,hK,hk⟩ := mass_small hd h A
  refine ⟨B+K,add_nonneg hB hK,?_⟩
  filter_upwards [hb,hk] with s hs hu ho M hM
  by_cases hm : M ≤ 16
  · exact ((hu ho M hM hm).mono (le_add_of_nonneg_left hB)).integral_le
  let R := 4 * ((s:ℝ)*M)
  have hr : (s:ℝ)*4 ≤ R/16 := by
    unfold R
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hm) (Nat.cast_nonneg (α := ℝ) s)]
  have hx : (0 : Site) ∈ innerBox R := by
    apply mem_box_iff_latticeRadius_le.mpr
    rw [latticeRadius_eq_zero.mpr rfl]; exact Nat.zero_le _
  have hv := hs ho R 4 le_rfl hr 0 hx
  have he : outerBox R = domain s M := by
    unfold outerBox domain R
    rw [show (4 * ((s:ℝ)*M)) / 4 = s*M by ring]
  simp only [he,cropped,ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid.translate_zero,Nat.cast_zero,neg_zero,Real.rpow_zero,mul_one] at hv
  change L2Bound ν.val.toMeasure (fun σ => affineIncrement ν s M A σ - affineIncrement ν s 4 A σ) B at hv
  have ha := hv.add (hu ho 4 le_rfl (by norm_num))
  exact (ha.congr (g := affineIncrement ν s M A) (.of_forall fun σ => sub_add_cancel _ _)).integral_le

end StressTensor.Affine
end
