module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Physical
public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Region
public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Main

/-! The same finite family of slot readings computes the flux for every
Gauss region avoiding the insertion points on its boundary. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Flux

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff
open QFTInfra.WightmanAxiom
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open ConformalCharge (Generator)
open ConformalCharge.Surface.Region (IsGaussRegion)
open scoped Classical

variable {Λ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {O : Set (Point 2)} {S : Measure (Point 2)} {N : Point 2 → Point 2}
    {J : Current} {n : ℕ} {x : Config 2 n}

/-- A localized test for the region is the sum of the individual
tests belonging to the enclosed points. -/
theorem region_sum (hJ : regular (Set.range x) J) (hx : Function.Injective x)
    (hO : IsGaussRegion O S N) (hs : ∀ i, x i ∉ frontier O) :
    Integrable (fun u => flux J u (N u)) S ∧
      -(∫ u, flux J u (N u) ∂S) = ∑ i, if x i ∈ O then slotCharge J x i else 0 := by
  let s := Finset.univ.filter (fun i => x i ∈ O)
  let χ : RealTest := ∑ i ∈ s, slotTest x i
  have hc : HasCompactSupport ⇑χ := by
    have hk : IsCompact (⋃ i, tsupport ⇑(slotTest x i)) :=
      isCompact_iUnion fun i => slot_compact x i
    refine HasCompactSupport.of_support_subset_isCompact hk fun u hu => ?_
    by_contra hn
    apply hu
    unfold χ
    rw [sum_apply]
    exact Finset.sum_eq_zero fun i _ =>
      image_eq_zero_of_notMem_tsupport (fun h => hn (Set.mem_iUnion.mpr ⟨i, h⟩))
  have he : ∀ p ∈ Set.range x, (χ : Point 2 → ℝ) =ᶠ[𝓝 p] fun _ =>
      O.indicator (fun _ => (1 : ℝ)) p := by
    rintro _ ⟨j, rfl⟩
    have ht : ∀ᶠ u in 𝓝 (x j), ∀ i, slotTest x i u = if i = j then 1 else 0 :=
      eventually_all.mpr fun i => slot_germ hx i j
    filter_upwards [ht] with u hu
    unfold χ
    rw [sum_apply]
    simp [hu, s, Set.indicator_apply]
  have hp : ∀ p ∈ Set.range x, p ∉ frontier O := by
    rintro _ ⟨i, rfl⟩
    exact hs i
  obtain ⟨hi, hg⟩ := region_charge hJ (Set.finite_range x) hO hp hc he
  have hd (i : Fin n) : Integrable (density J (slotTest x i)) volume := by
    refine density_integrable hJ (slot_compact x i) ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨_, slot_germ hx i j⟩
  refine ⟨hi, hg.trans ?_⟩
  unfold χ
  rw [charge_sum J (slotTest x) s (fun i _ => hd i)]
  exact Finset.sum_filter (s := Finset.univ) (fun i => x i ∈ O) (slotCharge J x)

theorem physical_flux (K : SeparatedKernel Λ) (τ : JointField.TensorLabel 2 Λ)
    (l : Fin n → Λ) (x : Config 2 n) (g : Generator) (u N : Point 2) :
    flux (physical K τ l x g) u N = Ward.flux K τ l x g u N := by
  simp only [flux, physical, Ward.flux, Finset.mul_sum, Complex.ofReal_mul, mul_assoc]

/-- The current contraction itself proves the flux clause, uniformly in
the labels of the additional fields and in the enclosing region. -/
theorem hasFluxLaw {K : SeparatedKernel Λ} {τ : JointField.TensorLabel 2 Λ}
    (Y : JointField 2 H Λ) (M : Set (Point 2) → VonNeumannAlgebra H)
    (hreg : ∀ n (l : Fin n → Λ) (x : Config 2 n) (g : Generator),
      Function.Injective x → regular (Set.range x) (physical K τ l x g)) :
    Ward.HasFluxLaw Y M τ K (response K τ) := by
  intro n l _ x hx g O S N hO hs
  have h := region_sum (hreg n l x g hx) hx hO hs
  simp only [physical_flux] at h
  exact h

end StressTensor.IsingIII.WardCharge.Observable.Local.Flux
end
