module

public import StressTensor.IsingIII.WardCharge.Surface.Readout
public import StressTensor.IsingIII.WardCharge.Surface.Region
import StressTensor.IsingIII.WardCharge.Surface.Boundary
import StressTensor.IsingIII.WardCharge.Surface.Localize
import StressTensor.IsingIII.WardCharge.Surface.Normal

/-! Enclose the boundary between two compact cutoffs agreeing near every
insertion. The localized current is a globally C¹ test field. Applying
the geometric Gauss law to this field yields the mixed surface reading. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Surface

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology ContDiff

open QFTInfra.WightmanAxiom (WightmanFamily)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion} {R : WightmanFamily 2}
    {k m : ℕ} {x : Config 2 k} {y : Config 2 m} {A : Fin k → Tensor}
    {χ : RealTest} {g : Generator} {K : MixedKernel} {r ε : ℝ} {o : Point 2}
    {U : Set (Point 2)} {S : Measure (Point 2)} {N : Point 2 → Point 2} {ψ : RealTest}

private theorem restrict_charge (K : MixedKernel) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (g : Generator) (hs : tsupport (χ : Point 2 → ℝ) ⊆ U) :
    (∫ u in U, integrand K x y A g χ u) = ∫ u, integrand K x y A g χ u := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  have h : (χ : Point 2 → ℝ) =ᶠ[𝓝 u] fun _ => 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun h => hu (hs h)
  exact Conformal.integrand_zero _ _ _ _ (Conformal.outside_window g h)

private theorem boundary_trace (hU : IsGaussRegion U S N) (K : MixedKernel)
    (x : Config 2 k) (y : Config 2 m) (A : Fin k → Tensor) (g : Generator)
    (hs : tsupport (χ : Point 2 → ℝ) ⊆ U)
    (ho : ∀ u ∈ closure U, (ψ : Point 2 → ℝ) =ᶠ[𝓝 u] fun _ => 1) :
    (fun u => localized K x y A g χ ψ u ⬝ᵥ N u) =ᵐ[S] fun u => flux K x y A g u (N u) := by
  filter_upwards [hU.boundary] with u hu
  rw [hU.isOpen.frontier_eq] at hu
  have hz : χ u = 0 := image_eq_zero_of_notMem_tsupport (fun h => hu.2 (hs h))
  rw [localized_dot, (ho u hu.1).eq_of_nhds, hz, sub_zero, one_mul]

/-- The divergence formula is used only on a globally smooth localization
of the current. Its values at the insertion points play no role. -/
theorem region_flux (h : IsMagneticCFTLimit ν z μ R Δ)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hs : IsSeparated x y) (A : Fin k → Tensor) (g : Generator)
    (hU : IsGaussRegion U S N) (hx : ∀ i, x i ∉ frontier U) (hy : ∀ j, y j ∉ frontier U) :
    Integrable (fun u => flux T.kernel x y A g u (N u)) S ∧
      -(∫ u, flux T.kernel x y A g u (N u) ∂S) =
        enclosed Δ T.kernel x y A g (U.indicator (fun _ => (1 : ℝ))) := by
  have hp : ∀ u ∈ Set.range x ∪ Set.range y, u ∉ frontier U := by
    rintro _ (⟨i,rfl⟩ | ⟨j,rfl⟩)
    · exact hx i
    · exact hy j
  obtain ⟨χ,ψ,hχ,hψ,hsub,ho,hP⟩ := boundary_cutoff hU.isOpen hU.compact
    ((Set.finite_range x).union (Set.finite_range y)) hp
  have hX (i) := hP (x i) (Or.inl (Set.mem_range_self i))
  have hY (j) := hP (y j) (Or.inr (Set.mem_range_self j))
  have he (i) := (hX i).2.trans (hX i).1.symm
  have hf (j) := (hY j).2.trans (hY j).1.symm
  have hL := localized_smooth hT.smooth hs he hf A g
  have hb := boundary_trace hU T.kernel x y A g hsub ho
  refine ⟨(hU.normal_integrable hL.continuous).congr hb, ?_⟩
  have hdiv := hU.gauss _ hL (localized_compact T.kernel x y A g hχ hψ)
  have hd : (∫ u in U, divField (localized T.kernel x y A g χ ψ) u) =
      ∫ u in U, -integrand T.kernel x y A g χ u := by
    refine setIntegral_congr_fun hU.isOpen.measurableSet fun u hu => ?_
    exact localized_div hT.smooth hT.symmetricTraceless hT.conserved hs he hf A g
      (ho u (subset_closure hu))
  rw [← integral_congr_ae hb, ← hdiv, hd, integral_neg, neg_neg, restrict_charge _ _ _ _ _ hsub]
  exact (charge_enclosed h hℓ hC hT hs A g hχ _ (fun i => (hX i).1) (fun j => (hY j).1)).2

end StressTensor.IsingIII.WardCharge.Surface
end
