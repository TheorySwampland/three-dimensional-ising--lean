module

public import StressTensor.Affine.Size

/-! First absolute moments of the weighted finite grids. The box for
the full scores is fixed before choosing the offset. Arbitrary signed
exterior tests enter only through their first absolute moment. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open UniqueCFT.Observation (integral_abs_le_of_sq)
open UniqueCFT.Report.Response (size size_nonneg)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate)

variable {ν : CriticalState} {A : Tensor} {R M B K : ℝ} {s : ℕ}
    {T : Finset Site} {G : SpinConfiguration → ℝ} (ρ : RealTest)

def cost (ρ : RealTest) (K : ℝ) := 27 * ‖ρ.toBoundedContinuousFunction‖ * K

theorem cost_nonneg (hK : 0 ≤ K) : 0 ≤ cost ρ K := by unfold cost; positivity

def cropped (ν : CriticalState) (s : ℕ) (M : ℝ) (A : Tensor) (x : Site) :=
  anchored ν (translate x (domain s M)) s x A

theorem cropped_local (hR : 0 < R) (hM : 0 ≤ M) (hm : (s:ℝ)*M ≤ R/16)
    {x : Site} (hx : x ∈ innerBox R) : SpinLocal (outerBox R) (cropped ν s M A x) :=
  (anchored_local _ _ _ _ _).mono (cropped_subset hR hM hm hx)

theorem cropped_mass (hB : 0 ≤ B)
    (hb : (∫ σ, affineIncrement ν s M A σ ^ 2 ∂ν.val.toMeasure) ≤ B^2)
    (x : Site) : size ν (cropped ν s M A x) ≤ B := by
  unfold cropped
  rw [← increment_shift]
  exact ((increment_local ν s M A).abs.integral_translate ν x).trans_le
    (integral_abs_le_of_sq ((increment_local ν s M A).memLp_two ν.val) hB hb)

theorem size_triangle {D : Finset Site} {F H : SpinConfiguration → ℝ}
    (hF : SpinLocal D F) (hH : SpinLocal D H) (ν : CriticalState) :
    size ν F ≤ size ν (fun σ => F σ - H σ) + size ν H := by
  unfold size
  rw [← integral_add ((hF.sub hH).abs.integrable ν.val) (hH.abs.integrable ν.val)]
  apply integral_mono (hF.abs.integrable ν.val)
    (((hF.sub hH).abs.integrable ν.val).add (hH.abs.integrable ν.val))
  exact fun σ => sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub (F σ) (H σ))

theorem probe_le (hR : 1 ≤ R) (hK : 0 ≤ K) (he : Exterior ν K R)
    (hT : Outside R T) (hG : SpinLocal T G)
    {F : Site → SpinConfiguration → ℝ}
    (hl : ∀ x ∈ innerBox R, SpinLocal (outerBox R) (F x))
    (hB : 0 ≤ B) (hb : ∀ x ∈ innerBox R, size ν (F x) ≤ B) :
    |probe ν ρ R s G F| ≤ cost ρ K * (R / s)^3 * B * size ν G := by
  have hsub : innerBox R ⊆ box ⌊R⌋₊ :=
    fun _ hh => mem_box_iff_latticeRadius_le.mpr
      ((mem_box_iff_latticeRadius_le.mp hh).trans (Nat.floor_mono (by linarith)))
  have hg := size_nonneg ν G
  have hc := (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun (i : Site) _ _ => abs_nonneg (ρ (latticePoint R⁻¹ i)))).trans (Unit.window_count ρ hR)
  unfold probe
  rw [abs_mul, abs_of_nonneg (show 0 ≤ (s : ℝ)^(-3:ℝ) by positivity)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (g := fun i => |ρ (latticePoint R⁻¹ i)| * (K * B * size ν G)) ?_))
      (by positivity : 0 ≤ (s:ℝ)^(-3:ℝ))).trans ?_
  · intro i hi
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((he T hT _ _ (hl i hi) hG).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb i hi) hK) hg))
      (abs_nonneg _)
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ K * B * size ν G))
    (by positivity : 0 ≤ (s:ℝ)^(-3:ℝ))).trans_eq ?_
  rw [cost, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_ofNat, div_pow, div_eq_mul_inv]
  ring

theorem probe_sub {D : Finset Site} (hG : SpinLocal T G)
    {F H : Site → SpinConfiguration → ℝ}
    (hl : ∀ x ∈ innerBox R, SpinLocal D (F x)) (hl' : ∀ x ∈ innerBox R, SpinLocal D (H x)) :
    probe ν ρ R s G F - probe ν ρ R s G H =
      probe ν ρ R s G (fun x σ => F x σ - H x σ) := by
  unfold probe
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun x hx => ?_)
  dsimp only
  rw [← mul_sub, ← integral_sub (((hl x hx).product hG).integrable ν.val)
    (((hl' x hx).product hG).integrable ν.val)]
  simp only [sub_mul]

theorem crop_le (hR : 1 ≤ R) (hK : 0 ≤ K) (he : Exterior ν K R)
    (hT : Outside R T) (hG : SpinLocal T G) (hM : 0 ≤ M) (hm : (s:ℝ)*M ≤ R/16)
    (hB : 0 ≤ B) (hb : ∀ x ∈ innerBox R, size ν (fun σ =>
      anchored ν (outerBox R) s x A σ - cropped ν s M A x σ) ≤ B) :
    |full ν ρ A R s G - probe ν ρ R s G (cropped ν s M A)| ≤
      cost ρ K * (R / s)^3 * B * size ν G := by
  have hl (x : Site) (_ : x ∈ innerBox R) := anchored_local ν (outerBox R) s x A
  have hl' (x : Site) (hx : x ∈ innerBox R) : SpinLocal (outerBox R) (cropped ν s M A x) :=
    cropped_local (zero_lt_one.trans_le hR) hM hm hx
  rw [full, probe_sub ρ hG hl hl']
  exact probe_le ρ hR hK he hT hG (fun x hx => (hl x hx).sub (hl' x hx)) hB hb

/-- Crude untruncated comparison for use when R/s is too large for the
translation estimate. -/
def Rough (ν : CriticalState) (ρ : RealTest) (A : Tensor) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, Odd s →
    ∀ R : ℝ, 64*(s:ℝ) ≤ R → ∀ T, Outside R T → ∀ G, SpinLocal T G →
      |full ν ρ A R s G| ≤ C * (R/s)^3 * size ν G

theorem rough (hm : MassBound ν A) (hc : CropBound ν A) : Rough ν ρ A := by
  obtain ⟨J,hJ,hj⟩ := hm
  obtain ⟨B,hB,hb⟩ := hc 0
  obtain ⟨K,hK,he⟩ := exists_exterior ν
  obtain ⟨r,hr⟩ := eventually_atTop.mp he
  have hh := cost_nonneg ρ hK.le
  refine ⟨cost ρ K * (B+J) + 1, by positivity, ?_⟩
  filter_upwards [hj,hb, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)]
    with s hs hu hv ho R hR T hT G hG
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast ho.pos
  have hp : 1 ≤ R := by linarith
  have hv' : r ≤ R := by linarith
  have hf : (s:ℝ)*4 ≤ R/16 := by linarith
  have hbs := hu ho R 4 le_rfl hf
  have hsize (x : Site) (hx : x ∈ innerBox R) :
      size ν (anchored ν (outerBox R) s x A) ≤ B + J := by
    apply (size_triangle (anchored_local _ _ _ _ _)
      (cropped_local (A := A) (zero_lt_one.trans_le hp) (by norm_num) hf hx) ν).trans
    exact add_le_add (by simpa only [Nat.cast_zero, neg_zero, Real.rpow_zero,
      mul_one,cropped] using hbs x hx) (cropped_mass hJ (hs ho _ le_rfl) x)
  refine (probe_le ρ hp hK.le (hr _ hv') hT hG (fun _ _ => anchored_local _ _ _ _ _)
    (add_nonneg hB hJ) hsize).trans ?_
  rw [mul_right_comm (cost ρ K) _ (B+J)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (by positivity)) (size_nonneg ν G)

end StressTensor.Affine
end
