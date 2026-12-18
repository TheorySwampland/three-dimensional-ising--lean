module

public import StressTensor.Affine.Main

/-! Window constants for the entire class of compact scalar tests at
once. The factor P controls the value, the derivative and the quadratic
Taylor remainder. It is never required to be strictly positive. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Family

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Report.Response (size size_nonneg)
open StressTensor.Affine.Exchange (WindowBound)

variable {ν : CriticalState} {ρ : RealTest} {A : Tensor} {P R E J : ℝ}
    {s : ℕ} {T : Finset Site} {G : SpinConfiguration → ℝ}

def Small (ρ : RealTest) := ∀ y ∈ tsupport ⇑ρ, ‖y‖ < 1/8

def Crude (ν : CriticalState) (A : Tensor) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ s : ℕ in atTop, Odd s →
    ∀ R : ℝ, 64*(s:ℝ) ≤ R → ∀ ρ : RealTest, ∀ P, WindowBound ρ P →
      ∀ T, Outside R T → ∀ G, SpinLocal T G →
        |full ν ρ A R s G| ≤ B*(R/s)^3*(P*size ν G)

def Compare (ν : CriticalState) (A : Tensor) (η κ : ℝ) : Prop :=
  ∃ B r c : ℝ, 0 ≤ B ∧ 0 < c ∧ ∀ R s t M L, Admissible r c R s t M L →
    ∀ ρ : RealTest, Small ρ → ∀ P, WindowBound ρ P →
      ∀ T, Outside R T → ∀ G, SpinLocal T G →
        |full ν ρ A R t G - full ν ρ A R s G| ≤
          B * (((t:ℝ)/R)^η + (R/t)^4 * (s:ℝ)^(-κ)) * (P * size ν G)

theorem cost_le (h : WindowBound ρ P) (he : 0 ≤ E) :
    cost ρ E ≤ 27*E*P := by
  have hh : ‖ρ.toBoundedContinuousFunction‖ ≤ P :=
    (BoundedContinuousFunction.norm_le h.nonneg).mpr fun x =>
      (Real.norm_eq_abs (ρ x)).trans_le (h.value x)
  rw [cost,mul_right_comm]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem scale_cost (h : WindowBound ρ P) (he : 0 ≤ E) (hJ : 0 ≤ J) (hr : 0 ≤ R) :
    cost ρ E * (R/s)^3 * J * size ν G ≤ 27*E*J * (R/s)^3 * (P*size ν G)
    := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (cost_le h he) (by positivity : 0 ≤ (R/s)^3)) hJ)
        (size_nonneg ν G)).trans_eq ?_
  ring

theorem crude (ν : CriticalState) (A : Tensor) : Crude ν A := by
  obtain ⟨J,hJ,hj⟩ := mass_bound ν A
  obtain ⟨B,hB,hb⟩ := crop_bound ν A 0
  obtain ⟨K,hK,he⟩ := exists_exterior ν
  obtain ⟨r,hr⟩ := eventually_atTop.mp he
  refine ⟨27*K*(B+J)+1, by positivity,?_⟩
  filter_upwards [hj,hb,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)]
    with s hs hu hv ho R hR ρ P hw T hT G hG
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast ho.pos
  have hp : 1 ≤ R := by linarith
  have hv' : r ≤ R := by linarith
  have hf : (s:ℝ)*4 ≤ R/16 := by linarith
  have hbs := hu ho R 4 le_rfl hf
  have hsize (x : Site) (hx : x ∈ innerBox R) :
      size ν (anchored ν (outerBox R) s x A) ≤ B + J := by
    apply (size_triangle (anchored_local _ _ _ _ _)
      (cropped_local (A := A) (zero_lt_one.trans_le hp) (by norm_num) hf hx) ν).trans
    refine add_le_add ?_ (cropped_mass hJ (hs ho _ le_rfl) x)
    simpa only [Nat.cast_zero,neg_zero,Real.rpow_zero,mul_one,cropped] using (hbs x hx)
  refine (probe_le ρ hp hK.le (hr _ hv') hT hG (fun _ _ => anchored_local _ _ _ _ _)
    (add_nonneg hB hJ) hsize).trans ((scale_cost hw hK.le (add_nonneg hB hJ)
      (zero_le_one.trans hp)).trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (by positivity)) (mul_nonneg hw.nonneg (size_nonneg ν G))

theorem crop (ν : CriticalState) (A : Tensor) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℕ in atTop, Odd s →
    ∀ R M : ℝ, 4 ≤ M → (s:ℝ) * M ≤ R/16 →
      ∀ ρ : RealTest, ∀ P, WindowBound ρ P → ∀ T, Outside R T → ∀ G, SpinLocal T G →
        |full ν ρ A R s G - cut ν ρ A G R s M| ≤
          C * (R/s)^3 * M^(-(N:ℝ)) * (P*size ν G) := by
  obtain ⟨B,hB,hb⟩ := crop_bound ν A N
  obtain ⟨K,hK,he⟩ := exists_exterior ν
  obtain ⟨r,hr⟩ := eventually_atTop.mp he
  refine ⟨27*K*B,by positivity,?_⟩
  filter_upwards [hb,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)]
    with s hu hv ho R M hM hm ρ P hw T hT G hG
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast ho.pos
  have hsm := mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg (α := ℝ) s)
  have hp : 1 ≤ R := by linarith
  have hv' : r ≤ R := by linarith
  have hm' : 0 < M := by linarith
  have hx := crop_le (A := A) ρ hp hK.le (hr R hv') hT hG hm'.le hm
    (mul_nonneg hB (Real.rpow_nonneg hm'.le _)) (hu ho R M hM hm)
  exact hx.trans ((scale_cost hw hK.le (mul_nonneg hB (Real.rpow_nonneg hm'.le _))
    (zero_le_one.trans hp)).trans_eq (by ring))

end StressTensor.Affine.Family
end
