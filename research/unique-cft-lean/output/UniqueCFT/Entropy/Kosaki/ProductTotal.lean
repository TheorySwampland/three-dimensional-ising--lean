module

public import UniqueCFT.Entropy.Kosaki.ProductVector
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Measurable rectangles are total for an arbitrary joint law.
Under a product law the indicators are pure tensors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Set Filter MeasureTheory Submodule
open scoped Topology RealInnerProductSpace

variable {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ}

/-- Test all events by first testing a generating intersection system. -/
theorem setIntegral_zero_of_pi {ρ : Measure Ω} {f : Ω → ℝ} (hf : Integrable f ρ)
    {m : MeasurableSpace Ω} {S : Set (Set Ω)}
    (hm : m ≤ mΩ) (hg : MeasurableSpace.generateFrom S = m)
    (hp : IsPiSystem S) (hu : Set.univ ∈ S)
    (h : ∀ s ∈ S, ∫ ω in s, f ω ∂ρ = 0) :
    ∀ s : Set Ω, MeasurableSet[m] s → ∫ ω in s, f ω ∂ρ = 0 := by
  have h0 : ∫ ω, f ω ∂ρ = 0 := by simpa using h _ hu
  intro s hs
  induction s, hs using MeasurableSpace.induction_on_inter hg.symm hp with
  | empty => simp
  | basic s hs => exact h _ hs
  | compl s hs ih =>
    have ht := integral_add_compl (hm s hs) hf
    rwa [ih, zero_add, h0] at ht
  | iUnion s hd hs ih =>
    rw [integral_iUnion (fun i => hm _ (hs i)) hd hf.integrableOn]
    simp [ih]

theorem rectangle_total {ρ : Measure (Ω × Ξ)} [IsFiniteMeasure ρ]
    {P : Submodule ℝ (Lp ℝ 2 ρ)} [P.HasOrthogonalProjection]
    (h : ∀ (s : Set Ω) (t : Set Ξ) (hs : MeasurableSet s) (ht : MeasurableSet t),
      indicatorConstLp 2 (hs.prod ht) (measure_ne_top ρ _) (1 : ℝ) ∈ P) :
    P = ⊤ := by
  apply Submodule.orthogonal_eq_bot_iff.mp
  refine eq_bot_iff.mpr fun f hf => ?_
  rw [Submodule.mem_bot]
  have hi := (Lp.memLp f).integrable (by norm_num)
  have hz : ∀ s, MeasurableSet s → ∫ ω in s, f ω ∂ρ = 0 := by
    refine setIntegral_zero_of_pi hi le_rfl generateFrom_prod isPiSystem_prod
      ⟨univ, MeasurableSet.univ, univ, MeasurableSet.univ, univ_prod_univ⟩ ?_
    rintro _ ⟨s, hs, t, ht, rfl⟩
    rw [← L2.inner_indicatorConstLp_one (MeasurableSet.prod hs ht) (measure_ne_top ρ _)]
    exact (Submodule.mem_orthogonal P _).mp hf _ (h s t hs ht)
  apply Lp.ext
  exact (hi.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => hz s hs).trans
    (Lp.coeFn_zero ℝ 2 ρ).symm

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem productVector_ae_of {u : Lp ℝ 2 μ} {v : Lp ℝ 2 ν} {f : Ω → ℝ} {g : Ξ → ℝ}
    (hu : u =ᵐ[μ] f) (hv : v =ᵐ[ν] g) :
    productVector u v =ᵐ[μ.prod ν] fun ω => f ω.1 * g ω.2 := by
  have hm : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
  have hn : MeasurePreserving Prod.snd (μ.prod ν) ν := measurePreserving_snd
  filter_upwards [productVector_ae u v, hm.quasiMeasurePreserving.ae hu,
    hn.quasiMeasurePreserving.ae hv] with ω h h₁ h₂
  rw [h, h₁, h₂]

theorem productVector_indicator {s : Set Ω} {t : Set Ξ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    productVector (indicatorConstLp 2 hs (measure_ne_top μ _) (1 : ℝ))
        (indicatorConstLp 2 ht (measure_ne_top ν _) (1 : ℝ)) =
      indicatorConstLp 2 (hs.prod ht) (measure_ne_top (μ.prod ν) _) (1 : ℝ) := by
  apply Lp.ext
  refine (productVector_ae_of indicatorConstLp_coeFn indicatorConstLp_coeFn).trans
    (EventuallyEq.trans ?_ indicatorConstLp_coeFn.symm)
  refine ae_of_all _ fun ω => ?_
  by_cases h₁ : ω.1 ∈ s <;> by_cases h₂ : ω.2 ∈ t <;> simp [h₁, h₂]

theorem productSpace_top :
    productSpace (⊤ : Submodule ℝ (Lp ℝ 2 μ)) (⊤ : Submodule ℝ (Lp ℝ 2 ν)) = ⊤ := by
  apply rectangle_total
  intro s t hs ht
  rw [← productVector_indicator hs ht]
  exact productVector_mem Submodule.mem_top Submodule.mem_top

end UniqueCFT.Entropy.Kosaki
end
