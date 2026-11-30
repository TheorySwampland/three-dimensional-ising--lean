module

public import Hilbert6.Spectral.Unbounded.Composition
public import Mathlib.Analysis.Complex.Basic

/-!
# Spectral cutoffs of a self-adjoint insertion

The cutoff integrates the bounded Borel multiplier `s 1_{|s| ≤ R}` against the
spectral projection measure of the insertion. Its operator norm is at most `R`.
On the domain of the insertion, the squared truncation error is the second
moment of the complementary part of the scalar spectral measure.
-/

@[expose] public section
noncomputable section

open Hilbert6.Spectral Hilbert6.Spectral.Unbounded MeasureTheory Set

namespace NonzeroQFT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →ₗ.[ℂ] H}

/-- The truncated real spectral variable, viewed as a complex multiplier. -/
def insertionCutoffMultiplier (R : ℝ) : ℝ → ℂ :=
  {s : ℝ | |s| ≤ R}.indicator (fun s : ℝ => (s : ℂ))

private lemma insertionCutoffMultiplier_bdd {R : ℝ} (hR : 0 ≤ R) :
    Measurable (insertionCutoffMultiplier R) ∧ ∀ x, ‖insertionCutoffMultiplier R x‖ ≤ R := by
  refine ⟨Complex.measurable_ofReal.indicator (measurableSet_le continuous_abs.measurable measurable_const), ?_⟩
  intro x
  by_cases hx : |x| ≤ R
  · simp [insertionCutoffMultiplier, hx, Real.norm_eq_abs]
  · simpa [insertionCutoffMultiplier, hx] using hR

/-- The bounded insertion `A 1_{[-R,R]}(A)`. -/
def insertionSpectralCutoff (hA : IsSelfAdjoint A) (R : ℝ) : H →L[ℂ] H :=
  (spectralMeasure hA).integral (insertionCutoffMultiplier R)

theorem norm_insertionSpectralCutoff_le (hA : IsSelfAdjoint A) {R : ℝ} (hR : 0 ≤ R) :
    ‖insertionSpectralCutoff hA R‖ ≤ R := by
  obtain ⟨hm, hb⟩ := insertionCutoffMultiplier_bdd hR
  exact ((spectralMeasure hA).norm_integral_le ⟨hm, R, hb⟩).trans (ciSup_le hb)


/-- The bounded cutoff is self-adjoint because its spectral multiplier is real. -/
theorem insertionSpectralCutoff_isSelfAdjoint (hA : IsSelfAdjoint A) {R : ℝ} (hR : 0 ≤ R) :
    IsSelfAdjoint (insertionSpectralCutoff hA R) := by
  obtain ⟨hm, hb⟩ := insertionCutoffMultiplier_bdd hR
  have hreal : (fun s => (starRingEnd ℂ) (insertionCutoffMultiplier R s)) = insertionCutoffMultiplier R := by
    funext s
    by_cases h : |s| ≤ R <;> simp [insertionCutoffMultiplier, h]
  change star ((spectralMeasure hA).integral (insertionCutoffMultiplier R)) = _
  rw [ContinuousLinearMap.star_eq_adjoint, ← (spectralMeasure hA).integral_conj ⟨hm, R, hb⟩, hreal]
  rfl

private lemma indicatorOne_mem {s : Set ℝ} (hs : MeasurableSet s) :
    s.indicator (1 : ℝ → ℂ) ∈ BddMeasurable ℝ := by
  refine ⟨measurable_const.indicator hs, 1, fun x => ?_⟩
  by_cases hx : x ∈ s <;> simp [hx]

private lemma spectralPmap_apply (hA : IsSelfAdjoint A) (v : A.domain) :
    ∃ hv : (v : H) ∈ integralDomain (spectralMeasure hA) (fun s : ℝ => (s : ℂ)),
      pmapIntegral (spectralMeasure hA) (fun s : ℝ => (s : ℂ)) ⟨v, hv⟩ = A v := by
  obtain ⟨hdom, happ⟩ := LinearPMap.ext_iff.mp (pmapIntegral_spectralMeasure hA)
  have hv : (v : H) ∈ (pmapIntegral (spectralMeasure hA) (fun s : ℝ => (s : ℂ))).domain :=
    by rw [hdom]; exact v.property
  exact ⟨hv, @happ (v : H) hv v.property⟩

/-- Exact error identity relating the cutoff vector and the scalar spectral measure. -/
theorem norm_sub_insertionSpectralCutoff_sq (hA : IsSelfAdjoint A) {R : ℝ} (hR : 0 ≤ R)
    (v : A.domain) :
    ‖A v - insertionSpectralCutoff hA R v‖ ^ 2 =
      ∫ s in {s : ℝ | R < |s|}, |s| ^ 2 ∂((spectralMeasure hA).assoc (v : H)) := by
  classical
  let μ := spectralMeasure hA
  let E := {s : ℝ | |s| ≤ R}
  let χ := E.indicator (1 : ℝ → ℂ)
  let χ' := Eᶜ.indicator (1 : ℝ → ℂ)
  let e (x : ℝ) : ℂ := x
  have hE : MeasurableSet E := measurableSet_le continuous_abs.measurable measurable_const
  have hχ : χ ∈ BddMeasurable ℝ := indicatorOne_mem hE
  have hχ' : χ' ∈ BddMeasurable ℝ := indicatorOne_mem hE.compl
  have hpartition : χ' + χ = 1 := by
    funext x
    by_cases hx : x ∈ E <;> simp [χ, χ', hx]
  have hparts : μ.integral χ' + μ.integral χ = 1 := by
    rw [← μ.integral_add hχ' hχ, hpartition, μ.integral_one]
  have hcut : χ * e = insertionCutoffMultiplier R := by
    funext x
    change E.indicator (1 : ℝ → ℂ) x * e x = E.indicator e x
    by_cases hx : x ∈ E <;> simp [hx]
  have hcutB : χ * e ∈ BddMeasurable ℝ := hcut ▸
    ⟨(insertionCutoffMultiplier_bdd hR).1, R, (insertionCutoffMultiplier_bdd hR).2⟩
  obtain ⟨hv, hav⟩ := spectralPmap_apply hA v
  let w : integralDomain μ e := ⟨v, hv⟩
  have hw : pmapIntegral μ e w = A v := hav
  obtain ⟨hlo, hloEq⟩ := integral_apply_pmapIntegral μ hχ Complex.measurable_ofReal w
  obtain ⟨hhi, hhiEq⟩ := integral_apply_pmapIntegral μ hχ' Complex.measurable_ofReal w
  have hloBound := (LinearPMap.ext_iff.mp (pmapIntegral_of_bddMeasurable μ hcutB)).2
  have heq : μ.integral χ (A v) = insertionSpectralCutoff hA R v := by
    rw [← hw, hloEq, @hloBound (v : H) hlo Submodule.mem_top]
    change μ.integral (χ * e) (v : H) = μ.integral (insertionCutoffMultiplier R) (v : H)
    rw [hcut]
  have htail : A v - insertionSpectralCutoff hA R v = pmapIntegral μ (χ' * e) ⟨v, hhi⟩ := by
    rw [← hhiEq, hw, ← heq, sub_eq_iff_eq_add]
    exact (congrArg (fun T : H →L[ℂ] H => T (A v)) hparts).symm
  rw [htail]
  refine (norm_sq_pmapIntegral μ (f := χ' * e) (hχ'.1.mul Complex.measurable_ofReal) ⟨v, hhi⟩).trans ?_
  rw [← integral_indicator (measurableSet_lt measurable_const continuous_abs.measurable)]
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  by_cases hs : |s| ≤ R
  · simp [χ', E, e, hs, not_lt.mpr hs]
  · simp [χ', E, e, hs, lt_of_not_ge hs, Real.norm_eq_abs]

/-- The difference of nested cutoffs is the larger spectral projection of the smaller tail. -/
theorem norm_insertionSpectralCutoff_sub_le_tail_of_mem_graph (hA : IsSelfAdjoint A)
    {v w : H} (hvw : (v, w) ∈ A.graph) {R S : ℝ} (hR : 0 ≤ R) (hRS : R ≤ S) :
    ‖(insertionSpectralCutoff hA S - insertionSpectralCutoff hA R) v‖ ≤
      ‖w - insertionSpectralCutoff hA R v‖ := by
  obtain ⟨u, rfl, rfl⟩ := A.mem_graph_iff.mp hvw
  let μ := spectralMeasure hA
  let E := {s : ℝ | |s| ≤ S}
  let χ := E.indicator (1 : ℝ → ℂ)
  let e (s : ℝ) : ℂ := s
  have hE : MeasurableSet E := measurableSet_le continuous_abs.measurable measurable_const
  have hχ : χ ∈ BddMeasurable ℝ := indicatorOne_mem hE
  have hbdd {T : ℝ} (hT : 0 ≤ T) : insertionCutoffMultiplier T ∈ BddMeasurable ℝ :=
    ⟨(insertionCutoffMultiplier_bdd hT).1, T, (insertionCutoffMultiplier_bdd hT).2⟩
  have hcut : χ * e = insertionCutoffMultiplier S := by
    funext s
    by_cases hs : |s| ≤ S <;> simp [χ, E, e, insertionCutoffMultiplier, hs]
  obtain ⟨hu, hau⟩ := spectralPmap_apply hA u
  let z : integralDomain μ e := ⟨u, hu⟩
  have hz : pmapIntegral μ e z = A u := hau
  obtain ⟨hdom, happly⟩ := integral_apply_pmapIntegral μ hχ Complex.measurable_ofReal z
  have hbounded := (LinearPMap.ext_iff.mp
    (pmapIntegral_of_bddMeasurable μ (hcut ▸ hbdd (hR.trans hRS)))).2
  have hlarge : μ.integral χ (A u) = insertionSpectralCutoff hA S u := by
    rw [← hz, happly, @hbounded (u : H) hdom Submodule.mem_top]
    change μ.integral (χ * e) (u : H) = μ.integral (insertionCutoffMultiplier S) (u : H)
    rw [hcut]
  have hfix : χ * insertionCutoffMultiplier R = insertionCutoffMultiplier R := by
    funext s
    by_cases hs : |s| ≤ R
    · simp [χ, E, insertionCutoffMultiplier, hs, hs.trans hRS]
    · simp [insertionCutoffMultiplier, hs]
  have hsmall : μ.integral χ (insertionSpectralCutoff hA R u) = insertionSpectralCutoff hA R u := by
    change (μ.integral χ * μ.integral (insertionCutoffMultiplier R)) (u : H) = _
    rw [← μ.integral_mul hχ (hbdd hR), hfix]
    rfl
  have hdiff : (insertionSpectralCutoff hA S - insertionSpectralCutoff hA R) (u : H) =
      μ.integral χ (A u - insertionSpectralCutoff hA R u) := by
    rw [sub_apply, map_sub, hlarge, hsmall]
  rw [hdiff, μ.integral_indicator hE]
  exact norm_apply_le_of_isStarProjection (μ.isStarProjection_apply E) _

/-- The scalar measure at the first iterate, expressed in terms of the measure
at the original vector. -/
theorem insertionSpectrum_assoc_apply (hA : IsSelfAdjoint A) (v : A.domain) :
    (spectralMeasure hA).assoc (A v) = ((spectralMeasure hA).assoc (v : H)).withDensity
      (fun x : ℝ => (‖(x : ℂ)‖₊ : ENNReal) ^ 2) := by
  obtain ⟨hv, hav⟩ := spectralPmap_apply hA v
  rw [← hav]
  exact assoc_pmapIntegral (spectralMeasure hA) Complex.measurable_ofReal ⟨v, hv⟩

end NonzeroQFT
