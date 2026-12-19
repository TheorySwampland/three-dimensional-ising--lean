module

public import StressTensor.IsingIII.TTT.Direction
import UniqueCFT.Conformal.Flow
import Mathlib.Data.Matrix.Basis

/-! Joint continuity in the nonzero inverted displacement and the
varying tests in the first two slots. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Ward

open Matrix Filter MeasureTheory QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open scoped Topology

variable {K : Kernel}

variable {X : Type*} [TopologicalSpace X] {p : X}

private theorem linear_eval (L : X → Tensor →ₗ[ℝ] ℝ)
    (hL : ∀ A, ContinuousAt (fun z => L z A) p) {M : X → Tensor} (hM : ContinuousAt M p) :
    ContinuousAt (fun z => L z (M z)) p := by
  have he (z : X) : L z (M z) = ∑ i, ∑ j, M z i j * L z (single i j 1) := by
    conv => lhs; rw [matrix_eq_sum_single (M z)]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hm : single i j (M z i j) = M z i j • (single i j 1 : Tensor) := by
      rw [smul_single, smul_eq_mul, mul_one]
    rw [hm, map_smul, smul_eq_mul]
  simp only [he, ContinuousAt]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  have hentry : Continuous (fun A : Tensor => A i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact (hentry.continuousAt.comp hM).tendsto.mul (hL _).tendsto

private theorem kernel_joint (h : IsAdmissible K)
    {x : X → Config 2 3} (hx : ContinuousAt x p) (hd : Function.Injective (x p))
    {A B : X → Tensor} (ha : ContinuousAt A p) (hb : ContinuousAt B p) (C : Tensor) :
    ContinuousAt (fun z => K (x z) ![A z, B z, C]) p := by
  have h₂ (U : Tensor) : ContinuousAt (fun z => K (x z) ![U, B z, C]) p := by
    let L (z : X) := (K (x z)).toLinearMap ![U, 0, C] 1
    have hL (V : Tensor) : ContinuousAt (fun z => L z V) p := by
      simp only [L, MultilinearMap.toLinearMap_apply, update_middle]
      exact ((h.smooth ![U, V, C]).continuousOn.continuousAt
        ((isOpen_distinct_config 3).mem_nhds hd)).comp hx
    simpa only [L, MultilinearMap.toLinearMap_apply, update_middle] using linear_eval L hL hb
  let L (z : X) := (K (x z)).toLinearMap ![0, B z, C] 0
  have hL (U : Tensor) : ContinuousAt (fun z => L z U) p := by
    simpa only [L, MultilinearMap.toLinearMap_apply, update_first] using h₂ U
  simpa only [L, MultilinearMap.toLinearMap_apply, update_first] using linear_eval L hL ha

theorem radius_cont : Continuous radius := by unfold radius; fun_prop

theorem kelvin_cont {u : Point 2} (hu : u ≠ 0) : ContinuousAt Kelvin.inv u := by
  exact ((radius_cont.continuousAt.pow 2).inv₀ (pow_ne_zero _ (radius_pos_of_ne _ hu).ne')).smul
    continuousAt_id

theorem reflected_cont {v : X → Point 2} (hv : ContinuousAt v p) (hn : v p ≠ 0)
    {A : X → Tensor} (ha : ContinuousAt A p) :
    ContinuousAt (fun z => transform (inversionMatrix (v z)) (A z)) p := by
  have hr : ContinuousAt inversionMatrix (v p) := by
    have hm : Continuous (fun u : Point 2 => vecMulVec u u) :=
      continuous_id.matrix_vecMulVec continuous_id
    exact continuousAt_const.sub ((continuousAt_const.div (radius_cont.continuousAt.pow 2)
      (pow_ne_zero _ (radius_pos_of_ne _ hn).ne')).smul hm.continuousAt)
  have ht : Continuous (fun Q : Tensor => Q.transpose) := continuous_id.matrix_transpose
  exact ((hr.comp hv).mul ha).mul (ht.continuousAt.comp (hr.comp hv))

/-- The finite inverted chart has continuous readings in every nonzero
direction even when the first two polarizations also vary. -/
theorem angular_cont (h : IsAdmissible K)
    {n : X → Point 2} (hn : ContinuousAt n p) (h₀ : n p ≠ 0) {A B : X → Tensor}
    (ha : ContinuousAt A p) (hb : ContinuousAt B p) (C : Tensor) :
    ContinuousAt (fun z => angular K (n z) (A z) (B z) C) p := by
  let m (z : X) := (2 : ℝ) • n z
  have hm : ContinuousAt m p := (continuousAt_const (y := (2 : ℝ))).smul hn
  have hm₀ : m p ≠ 0 := smul_ne_zero two_ne_zero h₀
  have hnm : n p ≠ m p := by
    unfold m
    rw [two_smul]
    exact fun he => h₀ (add_left_cancel ((add_zero _).trans he)).symm
  have hu := (kelvin_cont h₀).comp hn
  have hv := (kelvin_cont hm₀).comp hm
  have hw : ContinuousAt (fun z => weight (Kelvin.inv (n z)) (Kelvin.inv (m z)) 0) p := by
    simp only [weight, sub_zero]
    exact continuousAt_const.mul (((radius_cont.continuousAt.comp (hu.sub hv)).mul
      (radius_cont.continuousAt.comp hu) |>.mul (radius_cont.continuousAt.comp hv)).pow 3)
  have hx : ContinuousAt (fun z => ![Kelvin.inv (n z), Kelvin.inv (m z), (0 : Point 2)]) p := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · exact hu
    · exact hv
    · exact continuousAt_const
  exact hw.mul (kernel_joint h hx
    (injective_triple (Kelvin.inv_bijective.1.ne hnm) (inv_ne h₀) (inv_ne hm₀))
    (reflected_cont hn h₀ ha) (reflected_cont hm hm₀ hb) C)

end StressTensor.IsingIII.TTT.Ward
end
