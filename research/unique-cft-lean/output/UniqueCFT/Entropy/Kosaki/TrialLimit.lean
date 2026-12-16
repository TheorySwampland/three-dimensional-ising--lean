module

public import UniqueCFT.Entropy.Kosaki.Weak
public import UniqueCFT.Entropy.WordMutual

/-! Transfer from finite real density matrices to finite product tests on
a complex Hilbert space. Inner tests use real and imaginary recovery
matrices. Outer tests require a weak extraction, a lower bound on each
square and approximation of the three limiting scalars by product tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter Set MeasureTheory Matrix Mutual PulseWord.Algebra
open scoped Matrix.Norms.L2Operator Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B A' B' : VonNeumannAlgebra H}
    {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    {ρ : ∀ n, Matrix (I n × J n) (I n × J n) ℝ} {r d s C : ℝ}

/-- Strong approximation of the linear term and both squares of each
fixed inner test. The imaginary part may be discarded after approximation. -/
def InnerTrials (ρ : ∀ n, Matrix (I n × J n) (I n × J n) ℝ)
    (Ω : H) (A B : VonNeumannAlgebra H) : Prop :=
  ∀ u : Trial A B, ∃ Y Z : ∀ n, Matrix (I n × J n) (I n × J n) ℝ,
    Tendsto (fun n => (ρ n * Y n).trace) atTop (𝓝 (inner ℂ Ω (u.joint Ω)).re) ∧
    Tendsto (fun n => domainSquare (ρ n) (Y n) (Z n)) atTop (𝓝 (‖u.joint Ω‖ ^ 2)) ∧
    Tendsto (fun n => rangeSquare (product (ρ n)) (Y n) (Z n)) atTop (𝓝 (‖u.reference Ω‖ ^ 2))

/-- Localization of an extracted limit in the outer algebra is used
only through approximation of its three scalar expectation values. -/
def TrialClosure (Ω : H) (A B : VonNeumannAlgebra H) (r d s : ℝ) : Prop :=
  ∃ u : ℕ → Trial A B,
    Tendsto (fun n => (inner ℂ Ω ((u n).joint Ω)).re) atTop (𝓝 r) ∧
    Tendsto (fun n => ‖(u n).joint Ω‖ ^ 2) atTop (𝓝 d) ∧
    Tendsto (fun n => ‖(u n).reference Ω‖ ^ 2) atTop (𝓝 s)

theorem TrialClosure.le_resolvent (h : TrialClosure Ω A B r d s)
    (hΩ : ‖Ω‖ = 1) {t : ℝ} (ht : 0 < t) :
    2 * r - (t * d + s) ≤ resolvent Ω A B t := by
  obtain ⟨u, hr, hd, hs⟩ := h
  exact le_of_tendsto' ((hr.const_mul 2).sub ((hd.const_mul t).add hs))
    (fun n => (u n).le_resolvent hΩ ht)

theorem InnerTrials.comparison (h : InnerTrials ρ Ω A B) (hρ : ∀ n, (ρ n).PosSemidef) :
    InnerComparison ρ (resolvent Ω A B) := by
  intro t ht η hη
  have hl : resolvent Ω A B t - η < ⨆ u : Trial A B, u.objective Ω t :=
    sub_lt_self _ hη
  obtain ⟨u, hu⟩ := exists_lt_of_lt_ciSup hl
  obtain ⟨Y, Z, hr, hd, hs⟩ := h u
  refine ⟨Y, ?_⟩
  have hc := (hr.const_mul 2).sub ((hd.const_mul t).add hs)
  filter_upwards [hc.eventually_const_lt hu] with n hn
  exact hn.le.trans (complex_objective_le_real (hρ n) (product_posSemidef (hρ n)) ht (Y n) (Z n))

variable [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)]

/-- A bounded real sequence must admit localized weak limits along
further subsequences. This is not inferred from convergence of the laws. -/
def OuterTrials (ρ : ∀ n, Matrix (I n × J n) (I n × J n) ℝ)
    (Ω : H) (A B : VonNeumannAlgebra H) : Prop :=
  ∀ X : ∀ n, Matrix (I n × J n) (I n × J n) ℝ,
    (∃ M : ℝ, ∀ n, ‖X n‖ ≤ M) → ∀ φ : ℕ → ℕ, StrictMono φ →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ r d s : ℝ, WeakTestLimit ρ X (φ ∘ ψ) r d s ∧
      TrialClosure Ω A B r d s

theorem OuterTrials.comparison (h : OuterTrials ρ Ω A B)
    (hΩ : ‖Ω‖ = 1) :
    OuterComparison ρ (resolvent Ω A B) := by
  apply outerComparison_of_extraction
  intro X hX φ hφ
  obtain ⟨ψ, hψ, r, d, s, he, ha⟩ := h X hX φ hφ
  exact ⟨ψ, hψ, r, d, s, he, fun _ ht => ha.le_resolvent hΩ ht⟩

theorem InnerTrials.integrable (h : InnerTrials ρ Ω A B) (hΩ : ‖Ω‖ = 1)
    (hρ : ∀ n, (ρ n).PosSemidef) (hr : ∀ n, (ρ n).trace = 1)
    (hb : ∀ n, ProductBound (ρ n) C) :
    IntegrableOn (integrand (resolvent Ω A B)) (Ioi 0) :=
  (h.comparison hρ).integrable hρ hr hb
    ((integrand_continuous hΩ A B).aestronglyMeasurable measurableSet_Ioi)
    (fun _ ht => resolvent_lower hΩ A B ht)

/-- Inner and outer limits are allowed to differ. Finiteness of the
outer integral follows from inner approximation on a larger region. -/
theorem trial_info_sandwich (hΩ : ‖Ω‖ = 1) (hρ : ∀ n, (ρ n).PosSemidef)
    (hr : ∀ n, (ρ n).trace = 1) (hb : ∀ n, ProductBound (ρ n) C)
    (hi : InnerTrials ρ Ω A B) (ho : OuterTrials ρ Ω A' B')
    (hf : IntegrableOn (integrand (resolvent Ω A' B')) (Ioi 0)) :
    mutualInfo Ω A B ≤ liminf (fun n => info (ρ n)) atTop ∧
      liminf (fun n => info (ρ n)) atTop ≤ limsup (fun n => info (ρ n)) atTop ∧
      limsup (fun n => info (ρ n)) atTop ≤ mutualInfo Ω A' B' :=
  matrix_info_sandwich hρ hr hb (hi.integrable hΩ hρ hr hb) hf
    (hi.comparison hρ) (ho.comparison hΩ)

/-- No separate finiteness hypothesis is needed when the two test
algebras coincide. -/
theorem trial_info_tendsto (hΩ : ‖Ω‖ = 1) (hρ : ∀ n, (ρ n).PosSemidef)
    (hr : ∀ n, (ρ n).trace = 1) (hb : ∀ n, ProductBound (ρ n) C)
    (hi : InnerTrials ρ Ω A B) (ho : OuterTrials ρ Ω A B) :
    Tendsto (fun n => info (ρ n)) atTop (𝓝 (mutualInfo Ω A B)) :=
  matrix_info_tendsto hρ hr hb
    ((integrand_continuous hΩ A B).aestronglyMeasurable measurableSet_Ioi)
    (fun _ ht => resolvent_lower hΩ A B ht) (hi.comparison hρ) (ho.comparison hΩ)

end UniqueCFT.Entropy.Kosaki
end
