module

public import StressTensor.KernelScale.Polarization
public import StressTensor.Unit.Reconstruction
public import StressTensor.Mirror.Equivariance

/-! Exact transport of an individual one-ring polarization and its
finite shell prediction under coordinate permutations. -/

@[expose] public section
noncomputable section
namespace StressTensor.KernelScale

open MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Transfer UniqueCFT.Mixing
open UniqueCFT.Report.Spatial (Cube)
open StressTensor.Joint (stencil stress stress_local forecast forecast_local)

theorem stress_permute (ℓ : ℝ × ℝ) (t : ℝ) (g : Cube) (hg : ∀ i, g.reverse i = false)
    (x : Site) (A : Tensor) (σ : SpinConfiguration) :
    stress ℓ t (g.site x) (Unit.permute g A) σ =
      stress ℓ t x A (σ ∘ g.site) := by
  have ht (τ : SpinConfiguration) (y : Site) :
      latticeTensor ℓ τ y = latticeTensor ℓ (fun q => τ (q + y)) 0 := by
    rw [← tensor_translate, zero_add]
  have he : (fun q => (σ ∘ g.site) (q + x)) =
      (fun q => σ (q + g.site x)) ∘ g.site := by
    funext q
    exact congrArg σ (g.act_add q x)
  rw [stress, stress, ht σ, ht (σ ∘ g.site), he, contract_comm (Unit.permute g A),
    contract_comm A, Unit.contract_permute ℓ g hg]

private theorem mem_relabel (g : Cube) (x i : Site) (R : ℕ) :
    g.site i ∈ shell (g.site x) R ↔ i ∈ shell x R := by
  have he : g.site i - g.site x = g.site (i-x) := (g.act_sub i x).symm
  rw [mem_shell, mem_shell, he, Contact.cube_radius]

/-- The source of the predictor is allowed to change location as well
as polarization. Equality is pointwise on configurations. -/
theorem forecast_relabel (ν : CriticalState) (g : Cube) (x : Site) (R : ℕ)
    {F G : SpinConfiguration → ℝ} (hF : SpinLocal (stencil x) F)
    (hG : SpinLocal (stencil (g.site x)) G)
    (he : ∀ σ, G σ = F (σ ∘ g.site)) :
    forecast ν R (g.site x) G = fun σ => forecast ν R x F (σ ∘ g.site) := by
  have hp := forecast_local ν R x F
  have hp' : SpinLocal (shell (g.site x) R) (fun σ => forecast ν R x F (σ ∘ g.site)) :=
    fun σ τ hh => hp _ _ fun i hi => hh _ ((mem_relabel g x i R).mpr hi)
  refine Mirror.local_ext ν (forecast_local _ _ _ _) hp' ?_
  intro H hH
  have ht : SpinLocal (shell x R) (fun σ => H (σ ∘ g.site.symm)) := by
    intro σ τ hh
    apply hH
    intro i hi
    apply hh
    rw [← mem_relabel g x, Equiv.apply_symm_apply]
    exact hi
  have hh {W : Finset Site} {K : SpinConfiguration → ℝ} (hk : SpinLocal W K) :
      (∫ σ, K (σ ∘ g.site) * H σ ∂ν.val.toMeasure) =
        ∫ σ, K σ * H (σ ∘ g.site.symm) ∂ν.val.toMeasure := by
    refine Eq.trans ?_ (g.spin ν (hk.product ht))
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun σ => by
      have hc : (σ ∘ g.site) ∘ g.site.symm = σ := funext fun i =>
        congrArg σ (g.site.apply_symm_apply i)
      change K (σ ∘ g.site) * H σ = K (σ ∘ g.site) * H ((σ ∘ g.site) ∘ g.site.symm)
      rw [hc]
  refine (recordPrediction_pair ν.val hG hH).trans ?_
  simp_rw [he]
  rw [hh hF, hh hp]
  exact (recordPrediction_pair ν.val hF ht).symm

end StressTensor.KernelScale
end
