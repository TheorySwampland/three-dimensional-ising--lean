module

public import UniqueCFT.Conformal.Probe.Energy
public import UniqueCFT.Observation.Collision.Kernel

/-! Read the derivative on a genuine finite spin table. The pair
counterterm and every conditional average are computed on that same
table, before the change of coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory Observation.Collision Overlap

variable {B Ω X I : Type*} [Fintype Ω] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {p : B → Ω → ℝ} {ξ : Ω → X → ℝ} {h : ℝ} {n N : ℕ}

/-- The spatial kernel before applying a motion or magnetic weights. -/
def kernel (p : B → Ω → ℝ) (ξ : Ω → X → ℝ) (n : ℕ) (b : B) (x : Fin n → X) : ℝ :=
  weightedMoment (p b) 1 ξ x

/-- Scalar terms indexed by the time of the deformation and by a spatial
direction. The shift vector and the scalar divisor use the same h. -/
def spinTerms (p : B → Ω → ℝ) (ξ : Ω → X → ℝ) (n : ℕ)
    (h : ℝ) (e : I → X) (v : ℝ → X → I → ℝ)
    (k : I → X → X → ℝ) (t : ℝ) (i : I) : Terms B X n :=
  (Signals.of_shift ξ h (h • e i) (k i)).terms p (fun x => v t x i) n

variable {e : I → X} {v : ℝ → X → I → ℝ} {k : I → X → X → ℝ}

theorem kernel_components (t : ℝ) :
    Components e h (kernel p ξ n) (v t) (spinTerms p ξ n h e v k t) := by
  constructor
  · exact fun _ _ => rfl
  · rintro i ⟨b, x⟩ j
    rw [centered_single]
    exact Signals.of_shift_derivative p (fun y => v t y i) ξ h (h • e i) (k i) b x j

variable [MeasurableSpace B] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype I]
  {ρ : Measure B} [IsProbabilityMeasure ρ] {μ : Measure X} [SigmaFinite μ]
  {U : Set X} [IsFiniteMeasure (μ.restrict U)]
  {g : Geometry} {ε c K H P Q C : ℝ}

/-- Put together the finitely many velocity components and restrict the
square integral to the separated region that contains the tested paths.
The cutoff N appears only on the input side. -/
theorem budget_of_spin_terms
    (ht : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i,
      (spinTerms p ξ n h e v k t i).Conditional g ε p ξ H P N)
    (hr : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i,
      (spinTerms p ξ n h e v k t i).Regular ρ (μ.restrict U))
    (hcov : g.s.Covers ε N) (hk : ∀ i x y, k i x y = -k i y x)
    (mp : ∀ t, Measurable (fun x => p x t)) (hp : ∀ x t, 0 ≤ p x t)
    (hp1 : ∀ x, ∑ t, p x t = 1) (hc : 0 < c) (hK : 1 ≤ K)
    (hH : 0 ≤ H) (hP : 0 ≤ P) (hC : 1 ≤ C)
    (hL : labelConstant K c ≤ C) (hQ : Q ^ 3 * P ≤ C)
    (hw : g.Windows ρ p ξ (μ.restrict U) c K N)
    (hv : VolumeBound g.s (μ.restrict U) Q) :
    Budget ρ ((locations μ n).restrict (region U n ε)) h (axes e) (rates v)
      (kernel p ξ n)
      ((Fintype.card I * (H * g.s.constant C ^ n * Real.sqrt (n.factorial : ℝ) *
        g.s.target n)) ^ 2) := by
  refine budget_of_components (T := spinTerms p ξ n h e v k)
    (fun t _ => kernel_components t) (fun t htime i => (hr t htime i).derivative_memLp ε) ?_
  intro t htime i
  refine Terms.Conditional.bound (T := spinTerms p ξ n h e v k t i)
    (ht t htime i) (hr t htime i) hcov ?_ mp hp hp1 hc hK hH hP hC hL hQ hw hv
  intro z a b _
  exact (Signals.of_shift ξ h (h • e i) (k i)).terms_skew p
    (fun y => v t y i) (hk i) z a b

end UniqueCFT.Probe
end
