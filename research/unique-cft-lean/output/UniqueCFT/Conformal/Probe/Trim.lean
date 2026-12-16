module

public import UniqueCFT.Conformal.Probe.Buffer
public import UniqueCFT.Conformal.Probe.Collision
import Mathlib.Tactic.Linarith

/-! Simultaneous boundary and collision cutoffs. The deterministic
spatial measure is fixed while the exterior records can depend on the
microscopic index. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory Set Metric Filter Topology Observation.Collision

variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] {n : ℕ} {r : ℝ} {U : Set X}

theorem safe_compl_le {B : Type*} [MeasurableSpace B]
    {κ : Measure (B × (Fin n → X))} {f : B × (Fin n → X) → ℝ}
    (hf : Integrable f κ) (hn : ∀ z, 0 ≤ f z) :
    (∫ z in (univ ×ˢ safe U n r)ᶜ, f z ∂κ) ≤
      (∫ z in univ ×ˢ {x | ¬Separated r x}, f z ∂κ) +
      ∫ z in univ ×ˢ {x | ∃ i, x i ∈ (buffer U r)ᶜ}, f z ∂κ := by
  let C := (univ : Set B) ×ˢ {x : Fin n → X | ¬Separated r x}
  let E := (univ : Set B) ×ˢ {x : Fin n → X | ∃ i, x i ∈ (buffer U r)ᶜ}
  have hm : MeasurableSet ((univ : Set B) ×ˢ safe U n r)ᶜ :=
    (MeasurableSet.univ.prod (measurable_safe U n r)).compl
  have hc : MeasurableSet C := MeasurableSet.univ.prod (measurable_separated r).compl
  have he : MeasurableSet E := by
    apply MeasurableSet.univ.prod
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun i =>
      (measurable_pi_apply i) (closed_buffer _ _).measurableSet.compl
  rw [← integral_indicator hm, ← integral_indicator hc, ← integral_indicator he,
    ← integral_add (hf.indicator hc) (hf.indicator he)]
  apply integral_mono (hf.indicator hm) ((hf.indicator hc).add (hf.indicator he))
  intro z
  have hc₀ := indicator_nonneg (s := C) (fun x _ => hn x) z
  have he₀ := indicator_nonneg (s := E) (fun x _ => hn x) z
  by_cases hz : z ∈ ((univ : Set B) ×ˢ safe U n r)ᶜ
  · rw [indicator_of_mem hz]
    by_cases h : Separated r z.2
    · have hz' : z ∈ E := by
        refine ⟨mem_univ _, ?_⟩
        change ∃ i, z.2 i ∉ buffer U r
        by_contra! hn'
        apply hz
        exact ⟨mem_univ _, h, fun i _ => hn' i⟩
      exact (indicator_of_mem hz' f).symm.le.trans (le_add_of_nonneg_left hc₀)
    · have hz' : z ∈ C := ⟨mem_univ _, h⟩
      exact (indicator_of_mem hz' f).symm.le.trans (le_add_of_nonneg_right he₀)
  · rw [indicator_of_notMem hz]
    exact add_nonneg hc₀ he₀

variable {ι : Type*} {l : Filter ι} {B : ι → Type*} [∀ i, MeasurableSpace (B i)]
  {ρ : ∀ i, Measure (B i)} {μ : Measure X} [IsFiniteMeasure μ]
  {f : ∀ i, B i → (Fin n → X) → ℝ}

/-- Small quadratic tails at every sufficiently small fixed cutoff.
The microscopic threshold is allowed to depend on the cutoff. -/
def SmallTails (l : Filter ι) (ρ : ∀ i, Measure (B i)) (μ : Measure X)
    (U : Set X) (f : ∀ i, B i → (Fin n → X) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ r : ℝ, 0 < r → r ≤ d →
    ∀ᶠ i in l, (∫ z in (univ ×ˢ safe U n r)ᶜ, f i z.1 z.2 ^ 2
      ∂(ρ i).prod (locations μ n)) ≤ ε

/-- The single-label estimate only needs a measure cutoff. It need not
supply a rate as a function of the thickness of the boundary layer. -/
theorem smallTails_of_cuts (hu : IsOpen U) (hμ : ∀ᵐ x ∂μ, x ∈ U)
    (hf : ∀ᶠ i in l, MemLp (fun z => f i z.1 z.2) 2 ((ρ i).prod (locations μ n)))
    (hb : ∀ ε : ℝ, 0 < ε → ∃ η : ENNReal, 0 < η ∧ ∀ S : Set X,
      MeasurableSet S → μ S ≤ η → ∀ᶠ i in l,
      (∫ z in univ ×ˢ {x | ∃ k, x k ∈ S}, f i z.1 z.2 ^ 2 ∂(ρ i).prod (locations μ n)) ≤ ε)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ r : ℝ, 0 < r → r ≤ d → ∀ᶠ i in l,
      (∫ z in univ ×ˢ {x | ¬Separated r x}, f i z.1 z.2 ^ 2 ∂(ρ i).prod (locations μ n)) ≤ ε) :
    SmallTails l ρ μ U f := by
  intro ε hε
  obtain ⟨η, hη, hbd⟩ := hb _ (half_pos hε)
  obtain ⟨r₁, hr₁, h₁⟩ := buffer_measure μ hu hη
  obtain ⟨r₂, hr₂, h₂⟩ := hc _ (half_pos hε)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  intro d hd hd'
  obtain ⟨hd₁, hd₂⟩ := le_min_iff.mp hd'
  have he : μ (buffer U d)ᶜ ≤ η := by
    refine (measure_mono_ae ?_).trans (h₁ _ hd₁)
    exact hμ.mono fun _ hx hy => ⟨hx, hy⟩
  filter_upwards [hf, hbd _ (closed_buffer U d).measurableSet.compl he,
    h₂ d hd hd₂] with i hi hbi hci
  exact (safe_compl_le hi.integrable_sq (fun _ => sq_nonneg _)).trans
    ((add_le_add hci hbi).trans_eq (add_halves ε))

end UniqueCFT.Probe
end
