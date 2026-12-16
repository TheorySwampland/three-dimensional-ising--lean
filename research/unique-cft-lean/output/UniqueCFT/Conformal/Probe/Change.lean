module

public import UniqueCFT.Conformal.Probe.Interior
public import UniqueCFT.Conformal.Probe.Slice

/-! One good configuration set and its image under the path. The cost
of a translated derivative is bounded by the inverse Jacobian times the
collision estimate on that image. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory MeasureTheory.Measure Metric Set Filter

variable {X I B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  {μ : Measure X} [IsAddHaarMeasure μ]
  {G U L : Set X} {C r h D J ε : ℝ}
  {α : X → ℝ → X} {e : I → X} {v : ℝ → X → I → ℝ}

/-- Admissible motion of positions, uniformly for all small translations.
The target set L can be larger than the image of G but must still be
within the region of the derivative estimate. -/
structure Motion (μ : Measure X) (G L : Set X) (α : X → ℝ → X) (r J : ℝ) : Prop where
  measurable : Measurable (fun z : X × ℝ => α z.1 z.2)
  shift : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : X, ‖z‖ < r →
    Pullback (μ.restrict G) (μ.restrict L) (fun x => α x t - z) J

variable [MeasurableSpace B] {ρ : Measure B} [IsFiniteMeasure ρ] {f : B → X → ℝ}

/-- The microscopic kernel is evaluated for each exterior record b.
The same path is used for all b. -/
def displacement (f : B → X → ℝ) (α : X → ℝ → X) (y : B × X) : ℝ :=
  f y.1 (α y.2 1) - f y.1 (α y.2 0)

def transported (h : ℝ) (e : I → X) (v : ℝ → X → I → ℝ)
    (f : B → X → ℝ) (α : X → ℝ → X) (z : (B × X) × (ℝ × X)) : ℝ :=
  sample h e v (f z.1.1) (α z.1.2) z.2

/-- The derivative is only required on L, with no bound outside it. -/
def Budget (ρ : Measure B) (ω : Measure X) (h : ℝ) (e : I → X)
    (v : ℝ → X → I → ℝ) (f : B → X → ℝ) (D : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1,
    MemLp (fun y : B × X => directional h e (v t) (f y.1) y.2) 2 (ρ.prod ω) ∧
    (∫ y, directional h e (v t) (f y.1) y.2 ^ 2 ∂ρ.prod ω) ≤ D

theorem Motion.square (hm : Motion μ G L α r J)
    (φ : ContDiffBump (0 : X)) (hφ : φ.rOut ≤ r)
    (mv : ∀ i, Measurable fun z : ℝ × X => v z.1 z.2 i)
    (mf : Measurable fun z : B × X => f z.1 z.2)
    (hb : Budget ρ (μ.restrict L) h e v f D) :
    MemLp (transported h e v f α) 2
      ((ρ.prod (μ.restrict G)).prod (timeLaw.prod (shiftLaw μ φ))) ∧
    ∀ᵐ p ∂timeLaw.prod (shiftLaw μ φ), (∫ y, transported h e v f α (y, p) ^ 2
      ∂ρ.prod (μ.restrict G)) ≤ J * D := by
  have mt : Measurable (transported h e v f α) :=
    measurable_sample h e (f := fun y : B × X => f y.1)
      (α := fun y => α y.2) mv (mf.comp (measurable_fst.fst.prodMk measurable_snd))
      (hm.measurable.comp (measurable_fst.snd.prodMk measurable_snd))
  apply square_of_slices (κ := fun _ => ρ.prod (μ.restrict L))
    (F := fun p y => directional h e (v p.1) (f y.1) y.2)
    (T := fun p y => (y.1, α y.2 p.1 - p.2)) mt
  filter_upwards [quasiMeasurePreserving_fst.ae timeLaw_ae,
    quasiMeasurePreserving_snd.ae (shiftLaw_ae μ φ)] with p ht hz
  obtain ⟨hi, hc⟩ := hb p.1 ht
  exact ⟨(hm.shift p.1 ht p.2 (lt_of_lt_of_le hz hφ)).prod_left ρ, hi, hc,
    fun _ => rfl⟩

/-- A test threshold chosen before the mesh-dependent exterior space.
The deformation is fixed, with the microscopic step and the conditional
kernel still free. -/
theorem Motion.test (hm : Motion μ G L α r J)
    (hG : MeasurableSet G) (hGU : G ⊆ U) [IsFiniteMeasure (μ.restrict U)]
    (hC : 0 ≤ C) (hr : 0 < r) (hε : 0 < ε)
    (e : I → X) (he : ∀ i, ‖e i‖ ≤ 1)
    (mv : ∀ i, Measurable fun z : ℝ × X => v z.1 z.2 i) :
    ∃ ν : Measure (ℝ × X), IsProbabilityMeasure ν ∧
    ∃ d : ℝ, 0 < d ∧ ∀ h : ℝ, 0 < h → h ≤ d →
      ∀ {A : Type*} [MeasurableSpace A] {σ : Measure A} [IsFiniteMeasure σ],
      ∀ (g : A → X → ℝ) (D : ℝ),
      Measurable (fun z : A × X => g z.1 z.2) →
      (∫ y in (Set.univ ×ˢ G)ᶜ, displacement g α y ^ 2 ∂σ.prod (μ.restrict U)) ≤ ε →
      (∀ᵐ y ∂σ.prod (μ.restrict G), Interior μ e v (g y.1) (α y.2) C r h) →
      Budget σ (μ.restrict L) h e v g D →
      Tested (σ.prod (μ.restrict U)) ν (displacement g α) (J * D) ε := by
  obtain ⟨φ, hφ, d, hd, ht⟩ := tested_of_interior μ hC hr hε e he
  refine ⟨timeLaw.prod (shiftLaw μ φ), inferInstance, d, hd, ?_⟩
  intro h hh hh' A _ σ _ g D mg htail hi hb
  have hφ' : φ.rOut ≤ r := by linarith [φ.rOut_pos]
  obtain ⟨hs, hc⟩ := hm.square φ hφ' mv mg hb
  have hμ : (σ.prod (μ.restrict U)).restrict (Set.univ ×ˢ G) = σ.prod (μ.restrict G) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict_of_subset hGU]
  refine ht h hh hh' (fun y : A × X => g y.1) (fun y => α y.2) v
    (Set.univ ×ˢ G) (J * D) (MeasurableSet.univ.prod hG) htail ?_ ?_ ?_
  · rw [hμ]
    exact hi
  · rw [hμ]
    exact hs
  · rw [hμ]
    exact hc.mono fun _ hcost => hcost.trans (le_add_of_nonneg_right hε.le)

end UniqueCFT.Probe
end
