module

public import NonzeroQFT.InsertionDenseGram
public import NonzeroQFT.InsertionRealMidpoint
public import NonzeroQFT.OrderedProduct
import NonzeroQFT.OSSymmetry
import NonzeroQFT.TranslationAdjoint
import Mathlib.Logic.Equiv.Fin.Basic

/-! The real separated density as the Gram and vacuum trace of point words. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter OsterwalderSchraderAxiom
open scoped Topology InnerProductSpace

variable {μ : FieldLaw} {M : MomentDistribution} {K : CorrelationKernel}

/-- Separated moment densities are symmetric at configurations where they are continuous.
The relabeled bump family has exactly the same mixed moment at every radius. -/
theorem HasMeasurableSeparatedDensity.permute_at (hK : HasMeasurableSeparatedDensity M K)
    (hM : RepresentsFieldMoments μ M) {n : ℕ} {x : Config 2 n} (hx : Function.Injective x)
    (σ : Equiv.Perm (Fin n)) (hc : ContinuousAt (K n) x)
    (hc' : ContinuousAt (K n) (x ∘ σ)) : K n (x ∘ σ) = K n x := by
  let r (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hlim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let f (j : ℕ) (a : Fin n) : RealTest := unitBumpTest (x a) (r j) (hr j)
  have hf (j : ℕ) (a : Fin n) : IsUnitBumpAt (f j a) (x a) (r j) :=
    isUnitBumpAt_unitBumpTest _ _ _
  have h := tendsto_mixedMoment_of_unitBumpAt hM hK hx hc f (fun j _ => r j)
    (fun _ => hlim) (Eventually.of_forall hf)
  have h' := tendsto_mixedMoment_of_unitBumpAt hM hK (hx.comp σ.injective) hc'
    (fun j => f j ∘ σ) (fun j _ => r j) (fun _ => hlim)
    (Eventually.of_forall fun j a => hf j (σ a))
  exact tendsto_nhds_unique (h'.congr fun j => mixedMoment_permute μ (f j) σ) h

namespace InsertionOS

variable {m : FieldMirror} {D : Datum μ m} {k l : ℕ}

/-- Positive separated tuples on opposite sides of the reflecting plane remain separated
when concatenated, even if the original tuples share some points. -/
theorem injective_reflected_append_of_positive
    (hreflect : ∀ u, m.level (m.reflect u) = -m.level u)
    {x : Config 2 k} {y : Config 2 l} (hxi : Function.Injective x) (hyi : Function.Injective y)
    (hx : ∀ a, 0 < m.level (x a)) (hy : ∀ b, 0 < m.level (y b)) :
    Function.Injective (Fin.append (fun a => m.reflect.symm (x a)) y) := by
  refine Fin.append_injective_iff.mpr ⟨m.reflect.symm.injective.comp hxi, hyi, fun a b hab => ?_⟩
  have he := congrArg (fun u => m.level (m.reflect u)) hab
  simp only [ContinuousLinearEquiv.apply_symm_apply, hreflect] at he
  linarith only [he, hx a, hy b]

/-- The exact real point-word Gram identity for separated positive clusters. -/
theorem inner_of_isPointWord_of_continuousOn
    (hM : RepresentsFieldMoments μ M) (hK : HasMeasurableSeparatedDensity M K)
    (hcont : ContinuousOn (K (k + l)) {z | Function.Injective z})
    (hreflect : ∀ u, m.level (m.reflect u) = -m.level u)
    {x : Config 2 k} {y : Config 2 l} {v w : Hilbert D}
    (hv : IsPointWord D x v) (hw : IsPointWord D y w)
    (hxi : Function.Injective x) (hyi : Function.Injective y)
    (hx : ∀ a, 0 < m.level (x a)) (hy : ∀ b, 0 < m.level (y b)) :
    ⟪v, w⟫_ℂ = (K (k + l) (Fin.append (fun a => m.reflect.symm (x a)) y) : ℂ) := by
  have hs := injective_reflected_append_of_positive hreflect hxi hyi hx hy
  exact inner_of_isPointWord hM hK hv hw hx hy hs
    (hcont.continuousAt ((isOpen_setOf_injective_config 2 (k + l)).mem_nhds hs))

/-- The same Gram identity with the reflected labels in reverse order, as in (A41). -/
theorem inner_of_isPointWord_rev
    (hM : RepresentsFieldMoments μ M) (hK : HasMeasurableSeparatedDensity M K)
    (hcont : ContinuousOn (K (k + l)) {z | Function.Injective z})
    (hreflect : ∀ u, m.level (m.reflect u) = -m.level u)
    {x : Config 2 k} {y : Config 2 l} {v w : Hilbert D}
    (hv : IsPointWord D x v) (hw : IsPointWord D y w)
    (hxi : Function.Injective x) (hyi : Function.Injective y)
    (hx : ∀ a, 0 < m.level (x a)) (hy : ∀ b, 0 < m.level (y b)) :
    ⟪v, w⟫_ℂ = (K (k + l) (Fin.append (fun a => m.reflect.symm (x a.rev)) y) : ℂ) := by
  let z := Fin.append (fun a => m.reflect.symm (x a)) y
  let σ : Equiv.Perm (Fin (k + l)) := finSumFinEquiv.symm.trans
    ((Equiv.sumCongr Fin.revPerm (Equiv.refl (Fin l))).trans finSumFinEquiv)
  have hz : Function.Injective z := injective_reflected_append_of_positive hreflect hxi hyi hx hy
  have hopen := isOpen_setOf_injective_config 2 (k + l)
  have hperm := hK.permute_at hM hz σ (hcont.continuousAt (hopen.mem_nhds hz))
    (hcont.continuousAt (hopen.mem_nhds (hz.comp σ.injective)))
  have heq : z ∘ σ = Fin.append (fun a => m.reflect.symm (x a.rev)) y := by
    funext a
    refine Fin.addCases (fun b => ?_) (fun b => ?_) a <;> simp [z, σ]
  rw [← heq, hperm]
  exact inner_of_isPointWord_of_continuousOn hM hK hcont hreflect hv hw hxi hyi hx hy

end InsertionOS
end ConstructiveQFT.Model.Ising3D.ScalingLimit

namespace NonzeroQFT

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped InnerProductSpace

/-- The initial translation can be removed from a vacuum trace when it preserves
the vacuum functional. The two expressions use the same subsequent gaps. -/
theorem orderedMomentCutoff_eq_inner_orderedPointCutoff
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
    (Q : (Fin 3 → ℂ) → H →L[ℂ] H) (A : H →L[ℂ] H) (Ω : H) (t : ℝ)
    (z : Fin (n + 1) → Fin 3 → ℂ)
    (hΩ : ∀ w, ⟪Ω, Q (z 0 - orderedTimeShift (t / 2)) w⟫_ℂ = ⟪Ω, w⟫_ℂ) :
    orderedMomentCutoff Q A Ω t (orderedPointGap z) = ⟪Ω, orderedPointCutoff Q A Ω t z⟫_ℂ := by
  rw [orderedMomentCutoff, orderedPointCutoff, orderedApply_succ, orderedApply_succ]
  simp only [orderedMomentFactors, orderedPointFactors, Function.comp_def, Fin.cases_zero,
    Fin.cases_succ, ContinuousLinearMap.comp_apply, hΩ]

end NonzeroQFT

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open NonzeroQFT
open Filter OsterwalderSchraderAxiom
open scoped InnerProductSpace Topology

section

variable (ν : CriticalState) (p : NormalizationProbe) {a : ℕ → ℝ} {μ : FieldLaw}
    (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a) (hm : ProbeMomentsConverge ν p a μ)
    (i : Fin 3)

local notation "D" => datum_of_tangent ν p ha hw hm (coordinateFieldMirror i)
local notation "Q" => tangentTranslationOperator ν p ha hw hm i

/-- For the actual translation operator, the initial half-delay drops out of the
vacuum trace as soon as it lies inside the translation tube. -/
theorem orderedMomentCutoff_eq_inner_tangentOrderedPointCutoff
    {n : ℕ} {t : ℝ} {z : Fin (n + 1) → Fin 3 → ℂ} (A : Hilbert D →L[ℂ] Hilbert D)
    (hz : t / 2 < coordinateTubeMargin 0 (z 0)) :
    orderedMomentCutoff Q A (vacuum D) t (orderedPointGap z) =
      ⟪vacuum D, orderedPointCutoff Q A (vacuum D) t z⟫_ℂ := by
  have hpos : 0 < coordinateTubeMargin 0 (z 0 - orderedTimeShift (t / 2)) := by
    rwa [coordinateTubeMargin_sub_orderedTimeShift, sub_pos]
  apply orderedMomentCutoff_eq_inner_orderedPointCutoff
  intro w
  rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_tangentTranslationOperator ν p ha hw hm i hpos,
    tangentTranslationOperator_vacuum ν p ha hw hm i (by simpa using hpos)]

/-- A real point-vector limit identifies the corresponding vacuum-gap limit with
the real separated density. -/
theorem tendsto_tangentOrderedMomentCutoff_of_isPointWord
    {ι : Type*} {F : Filter ι} {M : MomentDistribution} {K : CorrelationKernel}
    (hM : RepresentsFieldMoments μ M) (hK : HasMeasurableSeparatedDensity M K)
    {n : ℕ} {x : Config 2 (n + 1)} {z : Fin (n + 1) → Fin 3 → ℂ} {v : Hilbert D}
    (hv : IsPointWord D x v) (hx : ∀ j, 0 < x j i) (hxi : Function.Injective x)
    (hc : ∀ n, ContinuousOn (K n) {z | Function.Injective z})
    (A : ι → Hilbert D →L[ℂ] Hilbert D) (t : ι → ℝ)
    (hz : ∀ᶠ d in F, t d / 2 < coordinateTubeMargin 0 (z 0))
    (hlim : Tendsto (fun d => orderedPointCutoff Q (A d) (vacuum D) (t d) z) F (𝓝 v)) :
    Tendsto (fun d => orderedMomentCutoff Q (A d) (vacuum D) (t d) (orderedPointGap z)) F
      (𝓝 (K (n + 1) x : ℂ)) := by
  rw [← inner_vacuum_of_isPointWord D hM hK hc hx hxi hv]
  refine (tendsto_const_nhds.inner hlim).congr' ?_
  filter_upwards [hz] with d hd
  exact (orderedMomentCutoff_eq_inner_tangentOrderedPointCutoff ν p ha hw hm i (A d) hd).symm

end

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
