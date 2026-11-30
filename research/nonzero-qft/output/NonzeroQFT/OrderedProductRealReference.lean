module

public import NonzeroQFT.OrderedProductPhysical
public import NonzeroQFT.OrderedProductPointLimit
public import NonzeroQFT.OrderedProductSuffix

/-! Exact positive-time suffixes of the bounded product in the Ising OS representation. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open NonzeroQFT NonzeroQFT.OrderedProductSuffix OsterwalderSchraderAxiom Set

private theorem ofReal_realTimeShift (t : ℝ) :
    (fun a => (realTimeShift t a : ℂ)) = orderedTimeShift t := by
  funext a
  by_cases h : a = 0 <;> simp [realTimeShift, orderedTimeShift, h]

theorem orderedPointFactors_id_eq_translation_link
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {n : ℕ}
    (Q : (Fin 3 → ℂ) → H →L[ℂ] H) (x : Fin (n + 1) → Fin 3 → ℝ) (t : ℝ) (j : Fin (n + 1)) :
    orderedPointFactors Q (ContinuousLinearMap.id ℂ H) t (fun a b => (x a b : ℂ)) j =
      Q (fun a => (link x t j a : ℂ)) := by
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [orderedPointFactors, Fin.cases_zero, ContinuousLinearMap.comp_id, link_zero]
    congr 1
    rw [← ofReal_realTimeShift]
    funext a
    simp only [Pi.sub_apply, Complex.ofReal_sub]
  · simp only [orderedPointFactors, Fin.cases_succ, ContinuousLinearMap.comp_id, link_succ]
    congr 1
    rw [← ofReal_realTimeShift]
    funext a
    simp only [orderedPointGap, Pi.sub_apply, Complex.ofReal_sub]

variable (ν : CriticalState) (p : NormalizationProbe) {a : ℕ → ℝ} {μ : FieldLaw}
    (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a) (hm : ProbeMomentsConverge ν p a μ)
    (i : Fin 3)

local notation "D" => datum_of_tangent ν p ha hw hm (coordinateFieldMirror i)
local notation "Q" => tangentTranslationOperator ν p ha hw hm i
local notation "axis" => (Pi.single i 1 : Point 2)

variable {M : MomentDistribution} {K : CorrelationKernel}
    (hM : RepresentsFieldMoments μ M) (hK : HasMeasurableSeparatedDensity M K)
    (hc : ∀ n, ContinuousOn (K n) {z | Function.Injective z}) {t : ℝ} (ht : 0 < t)

/-- The real right-to-left product in the OS Hilbert space has exact suffixes
with a common spectral cutoff estimate. -/
theorem nonempty_orderedCutoffReference_of_clearance {n : ℕ}
    (A : PointInsertion D hM hK hc ht) {B R₀ δ : ℝ} (hR₀ : 0 ≤ R₀)
    (q₀ : ℕ → ℝ → ℝ)
    (hthreshold : ∀ k ≤ n + 1, ∀ R : ℝ, R₀ ≤ R → q₀ k δ ≤ R ^ 2 / B)
    (htail : ∀ (k : ℕ) (y : Config 2 k) (hy : ∀ j, 0 < y j i) (hyi : Function.Injective y)
      (r : ℝ), 0 < r → (∀ j, r ≤ y j i) → (∀ j l, j ≠ l → r ≤ dist (y j) (y l)) →
      ∀ R : ℝ, 0 ≤ R → q₀ k r ≤ R ^ 2 / B →
      ‖pointOrbit D hM hK hc ht y hy hyi 1 -
        insertionSpectralCutoff A.selfAdjoint R (pointOrbit D hM hK hc ht y hy hyi 0)‖ ≤
        Real.sqrt B * orderedCutoffTailRate B R)
    {x : Fin (n + 1) → Fin 3 → ℝ} (hx : HasClearance x t δ) :
    Nonempty (OrderedCutoffReference A.selfAdjoint
      (orderedPointFactors Q (ContinuousLinearMap.id ℂ (Hilbert D)) t (fun a b => (x a b : ℂ)))
      (vacuum D) (canonicalOrderedPointWord D hM hK hc (fun a => orderedPhysicalPoint i (x a))) B R₀) := by
  let X (j : Fin (n + 2)) : Config 2 (tailSize j) :=
    fun a => orderedPhysicalPoint i (suffix x t j a)
  have hX (j : Fin (n + 2)) : AngularClusterMargin i δ (X j) := by
    simpa only [X, AngularClusterMargin, orderedPhysicalPoint_time] using hx.suffix j
  have hXp (j : Fin (n + 2)) (b : Fin (tailSize j)) : 0 < X j b i :=
    hx.positive.trans_le ((hX j).1 b)
  have hXi (j : Fin (n + 2)) : Function.Injective (X j) := by
    intro a b hab
    exact ((hX j).strictMono hx.positive).injective (congrFun hab i)
  let u (j : Fin (n + 2)) := canonicalOrderedPointWord D hM hK hc (X j)
  have hu (j : Fin (n + 2)) : IsPointWord D (X j) (u j) :=
    isPointWord_canonicalOrderedPointWord D hM hK hc (X j) (hXp j) (hXi j)
  let a (j : Fin (n + 1)) :=
    pointOrbit D hM hK hc ht (X j.succ) (hXp j.succ) (hXi j.succ) 1
  have hbase (l : ℕ) (hl : l = 0) (y : Config 2 l) :
      canonicalOrderedPointWord D hM hK hc y = vacuum D := by
    subst l
    exact canonicalOrderedPointWord_empty D hM hK hc y
  refine ⟨{
    suffix := u
    inserted := a
    last_eq := hbase _ (tailSize_last n) _
    first_eq := by
      simp only [u, X, suffix_zero]
      rfl
    step := ?_
    tail := ?_
  }⟩
  · intro j
    let d := orderedPhysicalPoint i (link x t j)
    have hd : 0 ≤ d i := by
      change 0 ≤ orderedPhysicalPoint i (link x t j) i
      rw [orderedPhysicalPoint_time]
      exact hx.positive.le.trans (hx.link j)
    have hY := isPointWord_finCast (tailSize_castSucc j) (hu j.castSucc)
    have htuple :
        (fun l : Fin (tailSize j.succ + 1) => X j.castSucc (l.cast (tailSize_castSucc j).symm)) =
          Fin.cons ((t / 2) • axis + d) (fun l => X j.succ l + t • axis + d) := by
      funext l
      change orderedPhysicalPoint i (suffix x t j.castSucc
        (l.cast (tailSize_castSucc j).symm)) = _
      rw [congrFun (suffix_step x t j) l, orderedPhysicalPoint_add]
      refine Fin.cases ?_ (fun b => ?_) l
      · simp [prefixedSuffix, realTimeShift, orderedPhysicalPoint_timeShift, d]
      · simp [prefixedSuffix, realTimeShift, orderedPhysicalPoint_add, orderedPhysicalPoint_timeShift, X, d]
    rw [htuple] at hY
    have he := (pointInsertion_real_step ν p ha hw hm i hM hK hc ht A (X j.succ)
      (hXp j.succ) (hXi j.succ) d hd (hu j.succ) hY).2
    rw [twoPointTubeCoordinates_orderedPhysicalPoint] at he
    rw [orderedPointFactors_id_eq_translation_link]
    exact he.symm
  · intro R hR j
    have heq := (hu j.succ).eq
      (isPointWord_pointOrbit_zero D hM hK hc ht (X j.succ) (hXp j.succ) (hXi j.succ))
      (hXp j.succ)
    rw [heq]
    exact htail _ _ _ _ δ hx.positive (hX j.succ).1 (fun _ _ h => (hX j.succ).le_dist h)
      R (hR₀.trans hR) (hthreshold _ (Nat.sub_le ..) R hR)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
