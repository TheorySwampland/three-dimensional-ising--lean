module

public import StressTensor.Unit.Exchange
public import StressTensor.Native.Reading
public import StressTensor.Joint.Spin
public import StressTensor.Conservation.Polarization
import Mathlib.Tactic.Ring

/-! Linearity and trace-free symmetry of the single-slot convergence
test. Every lattice equality holds in the original spin Hilbert space,
before coupling or conditioning. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT.Transfer
open UniqueCFT.Radial (Ambient)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Spatial (Cube)
open StressTensor.KernelScale (AtPolarization)
open StressTensor.Joint (stress stress_local pull)
open StressTensor.Mirror (reading reading_ae)
open StressTensor.Conservation (stf)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hs : IsScaleCovariant μ Δ}
    {P : Native.Response hμ hs} {V : Point 2 → ℝ → Ambient μ}
    {L : ℝ → ℝ × ℝ} {A B : Tensor}

theorem contract_sum (A B C : Tensor) :
    contract (A+B) C = contract A C + contract B C := by
  simp only [contract, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

def readingMap (ν : CriticalState) (ℓ : ℝ × ℝ) (a : ℝ) (o : Site) :
    Tensor →ₗ[ℝ] Lp ℝ 2 ν.val.toMeasure where
  toFun A := reading ν (stress_local ℓ a o A)
  map_add' A B := by
    apply Lp.ext
    filter_upwards [reading_ae ν (stress_local ℓ a o (A+B)), reading_ae ν (stress_local ℓ a o A),
      reading_ae ν (stress_local ℓ a o B), Lp.coeFn_add (reading ν (stress_local ℓ a o A))
        (reading ν (stress_local ℓ a o B))] with σ h ha hb he
    rw [h, he, Pi.add_apply, ha, hb, stress, stress, stress, contract_sum, add_div]
  map_smul' c A := by
    rw [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [reading_ae ν (stress_local ℓ a o (c • A)), reading_ae ν (stress_local ℓ a o A),
      Lp.coeFn_smul c (reading ν (stress_local ℓ a o A))] with σ h ha he
    rw [h, he, Pi.smul_apply, ha, smul_eq_mul, stress, stress, contract_smul_left, mul_div_assoc]

theorem pull_add (r : Realization ν p a μ) (n : ℕ) (ρ : ℝ) (ℓ : ℝ × ℝ)
    (o : Site) (A B : Tensor) :
    pull r n ρ (stress_local ℓ (a n) o (A+B)) =
      pull r n ρ (stress_local ℓ (a n) o A) + pull r n ρ (stress_local ℓ (a n) o B) := by
  have he : reading ν (stress_local ℓ (a n) o (A+B)) =
      reading ν (stress_local ℓ (a n) o A) + reading ν (stress_local ℓ (a n) o B) :=
    map_add (readingMap ν ℓ (a n) o) A B
  unfold pull
  rw [he, map_add, map_add]

theorem pull_smul (r : Realization ν p a μ) (n : ℕ) (ρ : ℝ) (ℓ : ℝ × ℝ)
    (o : Site) (c : ℝ) (A : Tensor) :
    pull r n ρ (stress_local ℓ (a n) o (c • A)) = c • pull r n ρ (stress_local ℓ (a n) o A) := by
  have he : reading ν (stress_local ℓ (a n) o (c • A)) =
      c • reading ν (stress_local ℓ (a n) o A) :=
    map_smul (readingMap ν ℓ (a n) o) c A
  unfold pull
  rw [he, map_smul, map_smul]

theorem response_add (P : Native.Response hμ hs) (V : Point 2 → ℝ → Ambient μ)
    (x : Point 2) (ρ : ℝ) (A B : Tensor) :
    (P.data V).stress x ρ (A+B) = (P.data V).stress x ρ A + (P.data V).stress x ρ B := by
  simp only [P.stress_image, map_add, Shear.profile, Submodule.coe_add, smul_add]

theorem response_smul (P : Native.Response hμ hs) (V : Point 2 → ℝ → Ambient μ)
    (x : Point 2) (ρ c : ℝ) (A : Tensor) :
    (P.data V).stress x ρ (c • A) = c • (P.data V).stress x ρ A := by
  rw [P.stress_image, P.stress_image, map_smul, Native.profile_smul, map_smul, map_smul]

def Reads (P : Native.Response hμ hs) (V : Point 2 → ℝ → Ambient μ)
    (L : ℝ → ℝ × ℝ) (A : Tensor) : Prop :=
  AtPolarization ν p μ L A (fun x ρ => (P.data V).stress x ρ A)

namespace Reads

theorem add (h : Reads P V L A) (g : Reads P V L B) : Reads P V L (A+B) := by
  intro b r x o ho ρ hρ
  simp only [response_add, pull_add, map_add]
  exact (h r x o ho ρ hρ).add (g r x o ho ρ hρ)

theorem smul (h : Reads P V L A) (c : ℝ) : Reads P V L (c • A) := by
  intro b r x o ho ρ hρ
  simp only [response_smul, pull_smul, map_smul]
  exact tendsto_const_nhds.smul (h r x o ho ρ hρ)

theorem exchange (h : Reads P V L A) (i j : Fin 3) :
    Reads P V L (permute (Cube.exchange i j) A) := by
  intro b r x o ho ρ hρ
  have he := AtPolarization.relabel h hμ (Cube.exchange i j) (fun _ => rfl) r x o ho ρ hρ
  simpa only [exchange_stress] using he

theorem equivalent (h : Reads P V L A) {Q : Native.Response hμ hs}
    (hW : P.W A = Q.W B)
    (hc : ∀ ℓ σ x, contract A (latticeTensor ℓ σ x) = contract B (latticeTensor ℓ σ x)) :
    Reads Q V L B := by
  intro b r x o ho ρ hρ
  have he : (P.data V).stress x ρ A = (Q.data V).stress x ρ B := by
    rw [P.stress_image, Q.stress_image, hW]
  simp only [← he]
  refine (h r x o ho ρ hρ).congr fun n => ?_
  have hu : reading ν (stress_local (L (b n)⁻¹) (b n) (o n) A) =
      reading ν (stress_local (L (b n)⁻¹) (b n) (o n) B) := by
    apply Lp.ext
    filter_upwards [reading_ae ν (stress_local (L (b n)⁻¹) (b n) (o n) A),
      reading_ae ν (stress_local (L (b n)⁻¹) (b n) (o n) B)] with σ ha hb
    rw [ha, hb, stress, stress, hc]
  unfold pull
  rw [hu]

theorem transpose (h : Reads P V L A) : Reads P V L A.transpose :=
  h.equivalent (P.W_symmetric _).symm fun ℓ σ x => (contract_transpose ℓ σ x A).symm

theorem traceless (h : Reads P V L A) (ha : A.trace = 0) : Reads P.traceless V L A :=
  h.equivalent (by rw [P.W_traceless, traceFree_of_zero ha]) fun _ _ _ => rfl

theorem of_stf (h : Reads P V L (stf A)) (hP : P.W 1 = 0) : Reads P V L A := by
  refine h.equivalent ?_ ?_
  · rw [stf, map_add, map_smul, map_smul, hP, smul_zero, add_zero, map_add, P.W_symmetric,
      ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]
  intro ℓ σ x
  rw [stf, contract_sum, contract_smul_left, contract_sum, contract_transpose,
    contract_smul_left, contract_one, tensor_trace]
  ring

end Reads
end StressTensor.Unit
end
