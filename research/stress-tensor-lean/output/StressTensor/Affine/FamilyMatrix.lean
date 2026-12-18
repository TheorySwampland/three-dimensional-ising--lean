module

public import StressTensor.Affine.FamilyPower
import Mathlib.Data.Matrix.Basis

/-! The nine coordinate polarizations place the physical threshold and
the constant before the tensor. The matrix and the test size factors
are retained, even when either is zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Family

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Report.Response (size size_nonneg)
open StressTensor.Affine.Exchange (WindowBound)
open StressTensor.Native.Cut (source source_pair)
open StressTensor.Unit (Regime)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {A : Tensor} {η κ l ω δ τ H : ℝ}
    {T : Finset Site} {G : SpinConfiguration → ℝ}

def test (ν : CriticalState) (ρ : RealTest) (l ω R S : ℝ) (hG : SpinLocal T G) :
    Tensor →ₗ[ℝ] ℝ where
  toFun A := ⟪source ν ρ R (side l S) (cutoff l ω S) A, Mirror.reading ν hG⟫
  map_add' _ _ := by rw [map_add,inner_add_left]
  map_smul' _ _ := by rw [map_smul,real_inner_smul_left, RingHom.id_apply,smul_eq_mul]

theorem test_apply (ν : CriticalState) (ρ : RealTest) (l ω R S : ℝ)
    (hG : SpinLocal T G) (A : Tensor) :
    test ν ρ l ω R S hG A = variableCut ν ρ A l ω R S G := by
  change ⟪source ν ρ R (side l S) (cutoff l ω S) A, Mirror.reading ν hG⟫ = _
  rw [variableCut,← source_pair (hG.memLp_two ν.val),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Mirror.reading_ae ν hG] with σ he
  rw [he,Real.inner_apply]

theorem matrix_le (F : Tensor →ₗ[ℝ] ℝ) {C : Fin 3 → Fin 3 → ℝ} {M : ℝ}
    (h : ∀ i j, |F (Matrix.single i j 1)| ≤ C i j * M)
    (hA : ∀ i j, |A i j| ≤ H) :
    |F A| ≤ (∑ i, ∑ j, C i j) * H * M := by
  have he : A = ∑ i, ∑ j, A i j • Matrix.single i j (1:ℝ) := by
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
    exact Matrix.matrix_eq_sum_single A
  have hp := (abs_nonneg _).trans (hA 0 0)
  rw [he,map_sum, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_sum, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [map_smul,smul_eq_mul,abs_mul]
  exact (mul_le_mul (hA i j) (h i j) (abs_nonneg _) hp).trans_eq (by ring)

def JointBound (ν : CriticalState) (l ω τ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R in atTop, ∀ S, R ≤ S → S ≤ 2*R →
    ∀ A : Tensor, ∀ H, (∀ i j, |A i j| ≤ H) →
      ∀ ρ : RealTest, Small ρ → ∀ P, WindowBound ρ P → ∀ T, Outside R T →
      ∀ G, SpinLocal T G →
        |variableCut ν ρ A l ω R R G| ≤ C * H * P * size ν G ∧
        |variableCut ν ρ A l ω R S G - variableCut ν ρ A l ω R R G| ≤
          C * H * P * R^(-τ) * size ν G

theorem joint_of_weighted (h : ∀ A, Weighted ν A l ω τ) : JointBound ν l ω τ := by
  choose C hC hc using fun i j : Fin 3 => h (Matrix.single i j 1)
  refine ⟨∑ i, ∑ j, C i j,Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC i j,?_⟩
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hc i)]
    with R hb S hs hs' A H hA ρ hi P hw T hT G hG
  let V := test ν ρ l ω R R hG
  let W := test ν ρ l ω R S hG
  have hv (i j : Fin 3) : |V (Matrix.single i j 1)| ≤ C i j * (P*size ν G) := by
    simp only [V,test_apply]
    exact (hb i j S hs hs' ρ hi P hw T hT G hG).1
  have hh (i j : Fin 3) :
      |(W-V) (Matrix.single i j 1)| ≤ C i j * (R^(-τ)*(P*size ν G)) := by
    simp only [LinearMap.sub_apply,V,W,test_apply,← mul_assoc]
    exact (hb i j S hs hs' ρ hi P hw T hT G hG).2.trans_eq (by ring)
  have ha := matrix_le V hv hA
  have hd := matrix_le (W-V) hh hA
  simp only [LinearMap.sub_apply,V,W,test_apply] at ha hd
  exact ⟨ha.trans_eq (by ring), hd.trans_eq (by ring)⟩

theorem joint (hx : ∀ A, Compare ν A η κ) (hη : 0 < η) (hκ : 0 < κ)
    (hr : Regime l ω δ τ) (hτ : τ ≤ l*η) (ht : τ ≤ (1-l)*κ - 4*l) :
    JointBound ν l ω τ :=
  joint_of_weighted fun A => (hx A).weighted hη hκ hr hτ ht

end StressTensor.Affine.Family
end
