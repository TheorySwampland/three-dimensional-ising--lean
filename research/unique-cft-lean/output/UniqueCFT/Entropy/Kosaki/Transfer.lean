module

public import UniqueCFT.Entropy.Kosaki.Comparison
public import UniqueCFT.Entropy.Kosaki.Exterior
public import UniqueCFT.Entropy.Kosaki.Inner
public import UniqueCFT.Entropy.Kosaki.Weights

/-! Positive-distance transfer from finite spin states to a vacuum algebra.

* `PatternWeights.model` and `PatternWeights.chart` give the finite
  two-copy representation, using `spinWeights` for the canonical reference.
* `CoupledDraw.approximation` assembles the common scalar L² data.
* `InnerTrials.of_twoCopy` recovers the inner tests.
* `OuterTrials.of_commutant` extracts bounded weak tests and identifies
  their physical evaluations from the exterior words and comparison trials.
* `trial_info_sandwich` and `trial_info_tendsto` pass to the entropy.

The outer proof never extends the physical state to all operators on the
two-copy Hilbert space. The commutant condition and strong approximations
are genuine model inputs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter Fiber MeasureTheory Transfer PulseWord.Algebra
open scoped Topology RealInnerProductSpace Matrix.Norms.L2Operator

variable {U V B C R : ℕ → Type*}
    [∀ n, Fintype (U n)] [∀ n, Fintype (V n)]
    [∀ n, Fintype (B n)] [∀ n, Fintype (C n)] [∀ n, Fintype (R n)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ∀ n, Matrix (U n × V n) (U n × V n) ℝ}
    {M : ∀ n, TwoCopy (ρ n) (B n) (C n) (R n)}
    {J : ∀ n, E →L[ℝ] DoubleSpace (U n) (V n) (B n) (C n)}

section

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    {A D : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (D n)]
    {T : ∀ n, A n → D n → ℝ} {e : E →ₗᵢ[ℝ] Lp ℝ 2 μ}

/-- All convergence hypotheses for this approximation are scalar
L² convergence on a fixed common sample space. -/
def CoupledDraw.approximation (L : CoupledDraw M T μ e)
    {δ : ℝ} {m : ℕ} (h : ∀ n, Fin m → R n → ℝ)
    (f : ∀ n, Fin m → B n → U n × V n → ℝ)
    (a : Fin m → E) (b : Fin m → Fin m → E)
    (hl : ∀ i, Tendsto (fun n => (L.draw n).lift (L.observable n (f n i))) atTop (𝓝 (e (a i))))
    (hr : ∀ i j, Tendsto (fun n => (L.draw n).lift (L.conditional n (h n) i j (f n j)))
      atTop (𝓝 (e (b i j))))
    (he : ∀ᶠ n in atTop, (∑ ω, (M n).p ω * ∑ u, (M n).g ω.1 u ^ 2 *
      ((M n).D ω u - separated (h n) (f n) ω u) ^ 2) ≤ δ ^ 2) :
    DensityApproximation M (StrongApproximation L.coupling.compare) δ where
  m := m
  h := h
  f := f
  a := a
  b := b
  left i := L.coupling.strong_of_tendsto ((hl i).congr fun n =>
    congrArg (L.draw n).lift (funext fun y => funext fun z =>
      ((M n).read_embed (L.chart n) (f n i) y z).symm))
  right i j := L.coupling.strong_of_tendsto ((hr i j).congr fun n =>
    congrArg (L.draw n).lift (funext fun y => funext fun z =>
      ((M n).read_conditionalVector (L.chart n) (h n) i j (f n j) y z).symm))
  error := he

end

variable [∀ n, DecidableEq (B n)] [∀ n, DecidableEq (U n)] [∀ n, DecidableEq (V n)]
    [TopologicalSpace.SeparableSpace E] [CompleteSpace E] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {v : E} {Ω : H} {P Q : VonNeumannAlgebra H} {W : Set (E →L[ℝ] E)}

/-- Only the retained tests must commute with the exterior. This allows
a classical record to restrict each matrix to specified diagonal blocks. -/
def ExteriorWordsOn (J : ∀ n, E →L[ℝ] DoubleSpace (U n) (V n) (B n) (C n))
    (W : Set (E →L[ℝ] E))
    (Keep : ∀ n, Matrix (U n × V n) (U n × V n) ℝ → Prop) : Prop :=
  ∀ y ∈ W, ∃ Y : ∀ n, DoubleSpace (U n) (V n) (B n) (C n) →L[ℝ]
      DoubleSpace (U n) (V n) (B n) (C n),
    StrongAction (StrongApproximation J) Y y ∧
    StrongAction (StrongApproximation J) (fun n => ContinuousLinearMap.adjoint (Y n))
      (ContinuousLinearMap.adjoint y) ∧
    ∀ᶠ n in atTop, ∀ T : Matrix (U n × V n) (U n × V n) ℝ,
      Keep n T → Commute (Y n) (act (B n × C n) T)

/-- Weak extraction for a restricted class of finite tests. -/
def OuterTrialsOn (ρ : ∀ n, Matrix (U n × V n) (U n × V n) ℝ)
    (Ω : H) (P Q : VonNeumannAlgebra H)
    (Keep : ∀ n, Matrix (U n × V n) (U n × V n) ℝ → Prop) : Prop :=
  ∀ T : ∀ n, Matrix (U n × V n) (U n × V n) ℝ,
    (∀ n, Keep n (T n)) → (∃ K : ℝ, ∀ n, ‖T n‖ ≤ K) → ∀ φ : ℕ → ℕ, StrictMono φ →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ r d s : ℝ, WeakTestLimit ρ T (φ ∘ ψ) r d s ∧
      TrialClosure Ω P Q r d s

/-- A common approximation to the physical density and strong comparison
words for the exterior commutant imply the outer test condition. The
comparison words may act on a larger region than the original tests. -/
theorem OuterTrialsOn.of_commutant
    {Keep : ∀ n, Matrix (U n × V n) (U n × V n) ℝ → Prop}
    (hρ : ∀ n, (ρ n).trace = 1)
    (hJ : ∀ n, ‖J n‖ ≤ 1)
    (hiso : ∀ a b, Tendsto (fun n => ⟪J n a, J n b⟫) atTop (𝓝 ⟪a, b⟫))
    (hv : StrongApproximation J (fun n => (M n).vacuum) v)
    (ha : ∀ δ : ℝ, 0 < δ → Nonempty (DensityApproximation M (StrongApproximation J) δ))
    (hw : ExteriorWordsOn J W Keep)
    (hc : ∀ x ∈ Set.centralizer W,
      Nonempty (ComparisonWords M (StrongApproximation J) x v Ω P Q)) :
    OuterTrialsOn ρ Ω P Q Keep := by
  intro T hkeep hT φ hφ
  obtain ⟨K, hK⟩ := hT
  have hb (n : ℕ) : ‖act (B (φ n) × C (φ n)) (T (φ n))‖ ≤ K :=
    (act_norm_le _ _).trans (hK (φ n))
  obtain ⟨ψ, x, hψ, _, hx⟩ := extract_weak_pairing
    (J := fun n => J (φ n)) (X := fun n => act (B (φ n) × C (φ n)) (T (φ n)))
    (fun n => hJ (φ n)) hb
  let k := φ ∘ ψ
  have hk := hφ.comp hψ
  have hm : x ∈ Set.centralizer W := by
    apply hx.mem_centralizer
    intro y hy
    obtain ⟨Y, hY, hA, hcomm⟩ := hw y hy
    refine ⟨fun n => Y (k n), hY.subsequence hk, hA.subsequence hk, ?_⟩
    filter_upwards [hk.tendsto_atTop.eventually hcomm] with n hn
    exact hn (T (k n)) (hkeep (k n))
  obtain ⟨A⟩ := hc x hm
  let D := A.subsequence hk
  have ha' (δ : ℝ) (hδ : 0 < δ) :=
    (ha δ hδ).map (fun a => a.subsequence hk)
  have hs := StrongApproximation.pair (J := fun n => J (k n)) (fun n => hJ (k n))
    (fun a b => (hiso a b).comp hk.tendsto_atTop)
  have hcomm := preservesBoundary_act (B := fun n => B (k n)) (C := fun n => C (k n))
    (fun n => T (k n))
  obtain ⟨r, hr, hr'⟩ := D.linear_limit (fun n => hρ (k n)) ha' hs hcomm hx
  obtain ⟨d, hd, hd'⟩ := D.square_lower (fun n => hρ (k n)) ha' hs hcomm hx
  have hp := hx.product_lower hs (hv.subsequence hk) ⟨_, StrongApproximation.self _ _⟩
  refine ⟨ψ, hψ, r, d, ‖ContinuousLinearMap.adjoint x v‖ ^ 2, ?_,
    D.trial, hr', hd', D.reference⟩
  constructor
  · exact hr.congr fun n => ((M (k n)).linear (T (k n))).symm
  · have he (n : ℕ) := (M (k n)).domain (T (k n))
    change SquareLower (fun n => domainPair (ρ (k n)) (T (k n)) (T (k n))) d
    simp only [he]
    exact hd
  · have he (n : ℕ) := (M (k n)).range (T (k n))
    change SquareLower (fun n => rangePair (Mutual.product (ρ (k n))) (T (k n)) (T (k n))) _
    simp only [he]
    exact hp

/-- A common approximation to the physical density and strong comparison
words for the exterior commutant imply the outer test condition. The
comparison words may act on a larger region than the original tests. -/
theorem OuterTrials.of_commutant
    (hρ : ∀ n, (ρ n).trace = 1)
    (hJ : ∀ n, ‖J n‖ ≤ 1)
    (hiso : ∀ a b, Tendsto (fun n => ⟪J n a, J n b⟫) atTop (𝓝 ⟪a, b⟫))
    (hv : StrongApproximation J (fun n => (M n).vacuum) v)
    (ha : ∀ δ : ℝ, 0 < δ → Nonempty (DensityApproximation M (StrongApproximation J) δ))
    (hw : ExteriorWords J W)
    (hc : ∀ x ∈ Set.centralizer W,
      Nonempty (ComparisonWords M (StrongApproximation J) x v Ω P Q)) :
    OuterTrials ρ Ω P Q := by
  have hw' : ExteriorWordsOn J W (fun _ _ => True) := by
    intro y hy
    obtain ⟨Y, hs, had, he⟩ := hw y hy
    exact ⟨Y, hs, had, he.mono fun _ hn T _ => hn T⟩
  intro T
  exact OuterTrialsOn.of_commutant hρ hJ hiso hv ha hw' hc T (fun _ => trivial)

end UniqueCFT.Entropy.Kosaki
end
