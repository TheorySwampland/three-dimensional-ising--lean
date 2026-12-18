module

public import StressTensor.Joint.Data
public import StressTensor.Sampling
public import UniqueCFT.Conformal.Radial.Space

/-! The one-slot predictor is linear in its polarization already on
the original magnetic coupling. This property passes to every strong
limit, prior to any construction of products of stress insertions. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT.Transfer
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Joint
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {z : ℝ → NormalizationFactor} {L : ℝ → ℝ × ℝ} {D : ShellData μ}

abbrev Insertion (μ : FieldLaw) := Point 2 → ℝ → Tensor → UniqueCFT.Radial.Ambient μ

def Linear (B : Insertion μ) : Prop :=
  ∀ x : Point 2, ∀ r : ℝ, 0 < r → ∃ T : Tensor →ₗ[ℝ] UniqueCFT.Radial.Ambient μ,
    ∀ A : Tensor, B x r A = T A

private theorem linear_source (ν : CriticalState) (ℓ : ℝ × ℝ) (a : ℝ) (o : Site) :
    ∃ T : Tensor →ₗ[ℝ] Mirror.Ambient ν,
      ∀ A, Mirror.reading ν (stress_local ℓ a o A) = T A := by
  let Y := fun A => Mirror.reading ν (stress_local ℓ a o A)
  have hadd (A B : Tensor) : Y (A+B) = Y A + Y B := by
    apply Lp.ext
    filter_upwards [Mirror.reading_ae ν (stress_local ℓ a o (A+B)),
      Mirror.reading_ae ν (stress_local ℓ a o A), Mirror.reading_ae ν (stress_local ℓ a o B),
      Lp.coeFn_add (Y A) (Y B)] with σ h hA hB he
    rw [he, Pi.add_apply]
    simp only [Y, h, hA, hB, stress, contract, Matrix.add_apply, add_mul, Finset.sum_add_distrib,
      add_div]
  have hsmul (c : ℝ) (A : Tensor) : Y (c • A) = c • Y A := by
    apply Lp.ext
    filter_upwards [Mirror.reading_ae ν (stress_local ℓ a o (c • A)),
      Mirror.reading_ae ν (stress_local ℓ a o A), Lp.coeFn_smul c (Y A)] with σ h hA he
    rw [he, Pi.smul_apply]
    simp only [Y, h, hA, stress, contract_smul_left, smul_eq_mul, mul_div_assoc]
  exact ⟨⟨⟨Y, hadd⟩, hsmul⟩, fun _ => rfl⟩

theorem linear_pull (r : Realization ν p a μ) (j : ℕ) (ρ : ℝ) (o : Site)
    (ℓ : ℝ × ℝ) :
    ∃ T : Tensor →ₗ[ℝ] Lp ℝ 2 (UniqueCFT.Coupling.law μ),
      ∀ A, pull r j ρ (stress_local ℓ (a j) o A) = T A := by
  obtain ⟨T, hT⟩ := linear_source ν ℓ (a j) o
  let P := (spinSpace (r.measure j) (shell o (layer ρ (a j)))).starProjection
  let V := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (r.spin j) (r.measure j)
  refine ⟨P.toLinearMap.comp (V.toLinearMap.comp T), fun A => ?_⟩
  rw [pull, hT]
  rfl

/-- Any realized vanishing-mesh sequence suffices for all polarizations.
The strong convergence hypothesis is never asked for an empty family. -/
theorem linear_of_single (r : Realization ν p a μ) {B : Insertion μ}
    (h : ∀ (x : Point 2) (o : ℕ → Site),
      Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 x) →
      ∀ ρ : ℝ, 0 < ρ → ∀ A : Tensor, Tendsto
        (fun j => pull r j ρ (stress_local (L (a j)⁻¹) (a j) (o j) A))
        atTop (𝓝 (bulkMap μ (B x ρ A)))) : Linear B := by
  intro x ρ hρ
  let o : ℕ → Site := fun j => roundSite (a j) x
  have hm : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨r.limit.1.2, Eventually.of_forall r.limit.1.1⟩
  have hx : Tendsto (fun j => latticePoint (a j) (o j)) atTop (𝓝 x) :=
    (sample_tendsto (x := ![x]) (p := sample ![x]) (fun _ => nearest _) 0).comp hm
  choose T hT using fun j => linear_pull r j ρ (o j) (L (a j)⁻¹)
  have ht (A : Tensor) : Tendsto (fun j => T j A) atTop (𝓝 (bulkMap μ (B x ρ A))) :=
    (h x o hx ρ hρ A).congr (fun j => hT j A)
  refine ⟨⟨⟨B x ρ, ?_⟩, ?_⟩, fun _ => rfl⟩
  · intro A B
    apply (bulkMap μ).injective
    rw [map_add]
    exact tendsto_nhds_unique ((ht (A + B)).congr fun j => map_add (T j) A B)
      ((ht A).add (ht B))
  · intro c A
    apply (bulkMap μ).injective
    rw [map_smul]
    exact tendsto_nhds_unique ((ht (c • A)).congr fun j => map_smul (T j) c A)
      ((ht A).const_smul c)

theorem linear_of_strong (hμ : IsSubsequentialScalingLimit ν p a μ)
    (h : Strong ν p μ z L D) : Linear D.stress := by
  obtain ⟨_, _, ⟨r⟩⟩ := exists_realization (ν := ν) hμ
  exact linear_of_single (L := L) r (fun x o ho ρ hρ => (h r x o ho ρ hρ).1)

end StressTensor.Lower
end
