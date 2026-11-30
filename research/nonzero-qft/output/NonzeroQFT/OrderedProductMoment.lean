module

public import NonzeroQFT.OrderedProductActual
public import NonzeroQFT.OrderedProductRealGram

/-! The holomorphic vacuum moment in absolute point and gap coordinates. -/

@[expose] public section
noncomputable section

namespace NonzeroQFT

/-- Recover the absolute points from the first point and the consecutive gaps. -/
def orderedPointOfGaps {G : Type*} [AddCommMonoid G] {n : ℕ}
    (first : G) (gaps : Fin n → G) (a : Fin (n + 1)) : G :=
  first + ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < a.val), gaps j

@[simp] theorem orderedPointOfGaps_zero {G : Type*} [AddCommMonoid G] {n : ℕ}
    (first : G) (gaps : Fin n → G) : orderedPointOfGaps first gaps 0 = first := by
  simp [orderedPointOfGaps]

@[simp] theorem orderedPointGap_orderedPointOfGaps {n : ℕ} (first : Fin 3 → ℂ)
    (gaps : Fin n → Fin 3 → ℂ) : orderedPointGap (orderedPointOfGaps first gaps) = gaps := by
  funext j
  have hset : (Finset.univ.filter (fun k : Fin n => k.val < j.succ.val)) =
      insert j (Finset.univ.filter (fun k : Fin n => k.val < j.castSucc.val)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, ← Fin.val_inj]
    omega
  rw [orderedPointGap, orderedPointOfGaps, orderedPointOfGaps, hset, Finset.sum_insert]
  · abel
  · simp

private theorem differentiable_orderedPointOfGaps {n : ℕ} (first : Fin 3 → ℂ) :
    Differentiable ℂ (orderedPointOfGaps (n := n) first) := by
  apply differentiable_pi.mpr
  intro a
  unfold orderedPointOfGaps
  fun_prop

private theorem orderedPointOfGaps_real {n : ℕ} (first : Fin 3 → ℝ) (gaps : Fin n → Fin 3 → ℝ) :
    orderedPointOfGaps (fun b => (first b : ℂ)) (fun a b => (gaps a b : ℂ)) =
      fun a b => (orderedPointOfGaps first gaps a b : ℂ) := by
  funext a b
  simp only [orderedPointOfGaps, Pi.add_apply, Finset.sum_apply, Complex.ofReal_add,
    Complex.ofReal_sum]

private theorem orderedPointOfGaps_mapsTo {n : ℕ} :
    Set.MapsTo (orderedPointOfGaps (orderedTimeShift 1)) (orderedGapTube n 0)
      (orderedPointTube n 0) := by
  intro g hg
  refine ⟨?_, by simpa using hg⟩
  norm_num [orderedPointOfGaps_zero, orderedTimeShift, coordinateTubeMargin_zero, Pi.single_apply]

end NonzeroQFT

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open NonzeroQFT OsterwalderSchraderAxiom

variable (ν : CriticalState) (p : NormalizationProbe) {a : ℕ → ℝ} {μ : FieldLaw}
    (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a) (hm : ProbeMomentsConverge ν p a μ)
    (i : Fin 3)

local notation "D" => datum_of_tangent ν p ha hw hm (coordinateFieldMirror i)
local notation "Q" => tangentTranslationOperator ν p ha hw hm i

/-- In the anchored gap coordinates, the finite-cutoff vacuum product is the
vacuum contraction of the corresponding absolute point product. -/
theorem orderedMomentCutoff_eq_inner_tangentOrderedPointCutoff_of_gaps
    {n : ℕ} {t : ℝ} (ht : t / 2 < 1) (A : Hilbert D →L[ℂ] Hilbert D)
    (g : Fin n → Fin 3 → ℂ) :
    orderedMomentCutoff Q A (vacuum D) t g =
      inner ℂ (vacuum D) (orderedPointCutoff Q A (vacuum D) t
        (orderedPointOfGaps (orderedTimeShift 1) g)) := by
  have hfirst : t / 2 < coordinateTubeMargin 0 (orderedPointOfGaps (orderedTimeShift 1) g 0) := by
    simpa [orderedTimeShift, coordinateTubeMargin_zero, Pi.single_apply] using ht
  simpa only [orderedPointGap_orderedPointOfGaps] using
    orderedMomentCutoff_eq_inner_tangentOrderedPointCutoff ν p ha hw hm i A hfirst

variable {M : MomentDistribution} {K : CorrelationKernel}
    (hM : RepresentsFieldMoments μ M) (hK : HasMeasurableSeparatedDensity M K)
    (hc : ∀ n, ContinuousOn (K n) {z | Function.Injective z})

include ν p ha hw hm

/-- The vacuum contraction of the holomorphic ordered vector extends the actual
real separated moment to the absolute ordered point tube. -/
theorem exists_tangent_holomorphicOrderedMoment
    (hcut : PointInsertionCutoffEstimate hM hK hc) (n : ℕ) :
    ∃ S : (Fin (n + 1) → Fin 3 → ℂ) → ℂ,
      DifferentiableOn ℂ S (orderedPointTube n 0) ∧
      ∀ x : Fin (n + 1) → Fin 3 → ℝ, (fun a b => (x a b : ℂ)) ∈ orderedPointTube n 0 →
        S (fun a b => (x a b : ℂ)) = (K (n + 1) (fun a => orderedPhysicalPoint i (x a)) : ℂ) := by
  obtain ⟨V, hV, hreal⟩ := exists_tangent_holomorphicOrderedPoint ν p ha hw hm i hM hK hc hcut n
  refine ⟨(innerSL ℂ (vacuum D)) ∘ V,
    (innerSL ℂ (vacuum D)).differentiable.comp_differentiableOn hV, ?_⟩
  intro x hx
  obtain ⟨hfirst, hgaps⟩ := mem_orderedPointTube_real.mp hx
  have htime : StrictMono (fun j => x j 0) :=
    Fin.strictMono_iff_lt_succ.mpr fun j => sub_pos.mp (hgaps j)
  have hfirst' : 0 < x 0 0 := by simpa only [zero_div] using hfirst
  have hpos (j : Fin (n + 1)) : 0 < orderedPhysicalPoint i (x j) i := by
    rw [orderedPhysicalPoint_time]
    exact hfirst'.trans_le (htime.monotone (Fin.zero_le j))
  have hxi : Function.Injective (fun j => orderedPhysicalPoint i (x j)) := by
    intro j k h
    exact htime.injective (by simpa only [orderedPhysicalPoint_time] using congrFun h i)
  exact inner_vacuum_of_isPointWord D hM hK hc hpos hxi (hreal x hx)

/-- The holomorphic vacuum moment in gap coordinates. Its first real point is
fixed at unit time and zero transverse displacement. -/
theorem exists_tangent_holomorphicOrderedGapMoment
    (hcut : PointInsertionCutoffEstimate hM hK hc) (n : ℕ) :
    ∃ S : (Fin n → Fin 3 → ℂ) → ℂ,
      DifferentiableOn ℂ S (orderedGapTube n 0) ∧
      ∀ g : Fin n → Fin 3 → ℝ, (fun a b => (g a b : ℂ)) ∈ orderedGapTube n 0 →
        S (fun a b => (g a b : ℂ)) =
          (K (n + 1) (fun a => orderedPhysicalPoint i
            (orderedPointOfGaps (Pi.single 0 (1 : ℝ)) g a)) : ℂ) := by
  obtain ⟨S, hS, hreal⟩ := exists_tangent_holomorphicOrderedMoment ν p ha hw hm i hM hK hc hcut n
  refine ⟨S ∘ orderedPointOfGaps (orderedTimeShift 1),
    hS.comp (differentiable_orderedPointOfGaps _).differentiableOn orderedPointOfGaps_mapsTo, ?_⟩
  intro g hg
  have hcast : (fun b : Fin 3 => ((Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) b : ℂ)) = orderedTimeShift 1 := by
    funext b
    by_cases hb : b = 0 <;> simp [orderedTimeShift, hb]
  have he := orderedPointOfGaps_real (Pi.single 0 (1 : ℝ)) g
  rw [hcast] at he
  exact (congrArg S he).trans (hreal _ (he ▸ orderedPointOfGaps_mapsTo hg))

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
