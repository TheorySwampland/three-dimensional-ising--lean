module

public import UniqueCFT.Lattice.PlaneReferenceFinite
public import UniqueCFT.Lattice.PlaneReferenceLimit
public import UniqueCFT.Lattice.Strip.Window.OddsLimit
public import UniqueCFT.Lattice.Strip.Window.PatchFactor

/-!
# The continuum reference identity from critical plane likelihoods

The sampled lattice laws are actual restrictions of the critical Ising
law. The two-sided finite odds bound transfers to the reciprocal density.
Only the reference ring needs strong convergence of predictors.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Likelihood

open Entropy Kosaki Planar Filter MeasureTheory QFTModel.Ising3D
open scoped Topology

variable {α β : Type*} [MeasurableSpace α] {V O R : MeasurableSpace β}
    [m₀ : MeasurableSpace β] {μ : Measure α} {μ₀ : Measure β}
    [IsFiniteMeasure μ] [IsFiniteMeasure μ₀] [Fact (R ≤ m₀)]
    {X : α → β} (hX : MeasurePreserving X μ μ₀)
    {ν : CriticalState} {σ : ℕ → α → SpinConfiguration}
    (hσ : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure)
    {S E F : ℕ → Finset PlaneSite} {k : β → ℝ}

/-- The closed subspace of tests of the given spin record in one realization. -/
abbrev planeSpinSpace (A : ℕ → Finset PlaneSite) (n : ℕ) :=
  spinRecordSpace ((plane_preserving ν).comp (hσ n)) (A n)

def ratioSample (ν : CriticalState) (σ : ℕ → α → SpinConfiguration)
    (S E F : ℕ → Finset PlaneSite) (n : ℕ) (ω : α) :=
  ratio (planeLaw ν) (S n) (E n) (F n) (planeRead (σ n ω))

theorem reference_of_ratio
    (hv : V ≤ m₀) (ho : O ≤ m₀) (hr : R ≤ O)
    (hd : ∀ n, Disjoint (S n) (E n ∪ F n))
    (hV : GermRecovery (sampleMap hX) (lpMeas ℝ ℝ V 2 μ₀)
      (planeSpinSpace hσ (fun n => S n ∪ E n)))
    (hO : GermRecovery (sampleMap hX) (lpMeas ℝ ℝ O 2 μ₀)
      (planeSpinSpace hσ (fun n => E n ∪ F n)))
    (hR : GermLimit (sampleMap hX) (lpMeas ℝ ℝ R 2 μ₀) (planeSpinSpace hσ E))
    {C : ℝ} (hC : 0 < C)
    (hb : ∀ᶠ n in atTop, ∀ ω, 1 ≤ C * ratioSample ν σ S E F n ω ∧
      ratioSample ν σ S E F n ω ≤ C)
    (hk : AEStronglyMeasurable k μ₀)
    (ht : TendstoInMeasure μ (ratioSample ν σ S E F) atTop (k ∘ X)) :
    Reference μ₀ V O R (fun z => (k z)⁻¹) ∧
      ∀ᵐ z ∂μ₀, 1 / C ≤ (k z)⁻¹ ∧ (k z)⁻¹ ≤ C := by
  let d n ω := (ratioSample ν σ S E F n ω)⁻¹
  have hm (n) : AEStronglyMeasurable (d n) μ :=
    ((measurable_ratio (planeLaw ν) (S n) (E n) (F n)).inv.comp
      ((plane_preserving ν).comp (hσ n)).measurable).aestronglyMeasurable
  have hq := hk.aemeasurable.inv.aestronglyMeasurable
  have hp : ∀ᵐ ω ∂μ, 0 < (k ∘ X) ω :=
    (limit_bounds ht hb).mono fun _ h => pos_of_mul_pos_right
      (zero_lt_one.trans_le h.1) hC.le
  have hi : TendstoInMeasure μ d atTop ((fun z => (k z)⁻¹) ∘ X) :=
    binary_in_measure (fun x _ => x⁻¹) ht ht hm
      (hp.mono fun _ h _ _ hu _ => hu.inv₀ h.ne')
  have hb' : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, d n ω ∈ Set.Icc (1 / C) C := by
    filter_upwards [hb] with n hn
    refine ae_of_all _ fun ω => ?_
    have hd' := pos_of_mul_pos_right (zero_lt_one.trans_le (hn ω).1) hC.le
    exact ⟨(one_div_le_one_div_of_le hd' (hn ω).2).trans_eq (one_div _),
      (inv_le_iff_one_le_mul₀ hd').mpr (hn ω).1⟩
  refine ⟨?_, coupled_mem_of_closed hX isClosed_Icc hq hb' hi⟩
  apply reference_of_germs hX hv ho hr hV hO hR hm hq hC.le _ hi
  · exact fun n _ hu => projection_inv_ratio ((plane_preserving ν).comp (hσ n))
      (positive_planeLaw ν) (hd n) hu
  · exact hb'.mono fun _ hn => hn.mono fun _ h =>
      (abs_of_nonneg ((one_div_pos.mpr hC).le.trans h.1)).le.trans h.2

/-- A cubic separator supplies both bounds from the critical state. -/
theorem reference_of_separation
    (hv : V ≤ m₀) (ho : O ≤ m₀) (hr : R ≤ O)
    (hd : ∀ n, Disjoint (S n) (E n ∪ F n))
    (hV : GermRecovery (sampleMap hX) (lpMeas ℝ ℝ V 2 μ₀)
      (planeSpinSpace hσ (fun n => S n ∪ E n)))
    (hO : GermRecovery (sampleMap hX) (lpMeas ℝ ℝ O 2 μ₀)
      (planeSpinSpace hσ (fun n => E n ∪ F n)))
    (hR : GermLimit (sampleMap hX) (lpMeas ℝ ℝ R 2 μ₀) (planeSpinSpace hσ E))
    (sep : UniqueCFT.Transfer.CubicSeparation (lifted S) (lifted F))
    (hk : AEStronglyMeasurable k μ₀)
    (ht : TendstoInMeasure μ (ratioSample ν σ S E F) atTop (k ∘ X)) :
    Reference μ₀ V O R (fun z => (k z)⁻¹) ∧
      ∃ C > 0, ∀ᵐ z ∂μ₀, 1 / C ≤ (k z)⁻¹ ∧ (k z)⁻¹ ≤ C := by
  obtain ⟨C,hC,h⟩ := eventual_ratio_bounds ν sep
  have hc := zero_lt_one.trans_le hC
  obtain ⟨h₁,h₂⟩ := reference_of_ratio hX hσ hv ho hr hd hV hO hR hc
    (h.mono fun n hn ω => hn (E n) (planeRead (σ n ω))) hk ht
  exact ⟨h₁,C,hc,h₂⟩

end UniqueCFT.StripWindow.Likelihood
end
