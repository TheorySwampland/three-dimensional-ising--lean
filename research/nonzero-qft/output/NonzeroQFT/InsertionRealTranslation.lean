module

public import NonzeroQFT.InsertionDenseGram
public import NonzeroQFT.TranslationOperator
import NonzeroQFT.RegularityMoment

/-! Real translations of positive-time point words in the OS Hilbert space. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open NonzeroQFT OsterwalderSchraderAxiom
open scoped NNReal

local notation "P₂" => EuclideanSpace ℝ (Fin 2)

section Forward

variable {μ : FieldLaw} {m : FieldMirror} {v : Point 2} {k : ℕ}
  (D : Datum μ m) (hv : PacketNormal m v) (transverse : P₂ →L[ℝ] Point 2)
    (hy : ∀ y, m.reflect (transverse y) = transverse y)
    (contract : ∀ (t : ℝ≥0) (y : P₂) (P : Word m →₀ ℂ),
      ‖polynomial D (action (translationWord hv transverse hy t y) P)‖ ≤ ‖polynomial D P‖)

/-- A forward translate of a point word has the uniform bump approximation at the shifted centers. -/
theorem isPointWord_translationHilbert (s : ℝ≥0) (y : P₂) {x : Config 2 k} {X : Hilbert D}
    (hx : ∀ i, 0 < m.level (x i)) (hX : IsPointWord D x X) :
    IsPointWord D (fun i => x i + (s : ℝ) • v + transverse y)
      (translationHilbert D hv transverse hy contract s y X) := by
  let a := (s : ℝ) • v + transverse y
  obtain ⟨R, hR, hpos⟩ := m.exists_positive_center_radius x hx
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := hX ε hε
  refine ⟨min δ R, lt_min hδ hR, fun f hf => ?_⟩
  have hg (i : Fin k) : IsUnitBumpAt (shiftProbe (-a) (f i).val) (x i) (min δ R) := by
    have hfi : IsUnitBumpAt (f i).val (x i + a) (min δ R) := by
      simpa only [a, add_assoc] using hf i
    simpa only [add_neg_cancel_right] using (hfi.shift (-a))
  let g (i : Fin k) : Probe m := Probe.ofUnitBumpAt (hg i)
    (fun z hz => hpos i z (Metric.closedBall_subset_closedBall (min_le_right δ R) hz))
  have hgshift (i : Fin k) : translationProbe hv transverse hy s y (g i) = f i := by
    apply Subtype.ext
    change shiftProbe a (shiftProbe (-a) (f i).val) = (f i).val
    rw [shiftProbe_shiftProbe, add_neg_cancel]
    apply SchwartzMap.ext
    intro z
    simp
  have hword : translationHilbert D hv transverse hy contract s y (word D (wordOfProbes g)) =
      (word D (wordOfProbes f) : Hilbert D) := by
    simp only [word, translationHilbert_polynomial, action_single, translationWord,
      wordOfProbes, List.map_ofFn, Function.comp_def, hgshift]
  have hdist := hδf g (fun i => (hg i).mono (min_le_left δ R))
  rw [← hword, dist_eq_norm, ← map_sub]
  exact (norm_translationHilbert_apply_le D hv transverse hy contract s y _).trans_lt
    (by rwa [← dist_eq_norm])

/-- Forward translation acts on a positive point word by shifting every center. -/
theorem translationHilbert_pointWord
    (s : ℝ≥0) (y : P₂) {x : Config 2 k} {X Y : Hilbert D}
    (hx : ∀ i, 0 < m.level (x i)) (hX : IsPointWord D x X)
    (hY : IsPointWord D (fun i => x i + (s : ℝ) • v + transverse y) Y) :
    translationHilbert D hv transverse hy contract s y X = Y := by
  refine (isPointWord_translationHilbert D hv transverse hy contract s y hx hX).eq hY (fun i => ?_)
  rw [hv.level_add, hv.level_add, hv.level_smul, hv.level_eq_zero_of_fixed (hy y), add_zero]
  exact add_pos_of_pos_of_nonneg (hx i) (mul_nonneg s.property hv.positive.le)

end Forward

variable (ν : CriticalState) (p : NormalizationProbe) {a : ℕ → ℝ} {μ : FieldLaw}
    (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a) (hm : ProbeMomentsConverge ν p a μ)
    (j : Fin 3)

local notation "D" => datum_of_tangent ν p ha hw hm (coordinateFieldMirror j)

/-- The actual tangent translation preserves uniform point-word approximation at real parameters. -/
theorem isPointWord_tangentTranslationOperator (g : RealTranslation) {k : ℕ} {x : Config 2 k}
    {X : Hilbert D} (hx : ∀ i, 0 < (coordinateFieldMirror j).level (x i))
    (hX : IsPointWord D x X) :
    IsPointWord D (fun i => x i + (g.1 : ℝ) • (Pi.single j 1 : Point 2) + coordinatePacketTransverse j g.2)
      (tangentTranslationOperator ν p ha hw hm j (realTranslationPoint g) X) := by
  rw [tangentTranslationOperator_real, tangentRealTranslation]
  exact isPointWord_translationHilbert D (coordinate_packetNormal j) (coordinatePacketTransverse j)
    (coordinatePacketTransverse_reflect j) _ g.1 g.2 hx hX

/-- At real parameters the tangent translation operator shifts the centers of a point word. -/
theorem tangentTranslationOperator_pointWord (g : RealTranslation) {k : ℕ} {x : Config 2 k}
    {X Y : Hilbert D} (hx : ∀ i, 0 < (coordinateFieldMirror j).level (x i))
    (hX : IsPointWord D x X)
    (hY : IsPointWord D
      (fun i => x i + (g.1 : ℝ) • (Pi.single j 1 : Point 2) + coordinatePacketTransverse j g.2) Y) :
    tangentTranslationOperator ν p ha hw hm j (realTranslationPoint g) X = Y := by
  rw [tangentTranslationOperator_real, tangentRealTranslation]
  exact translationHilbert_pointWord D (coordinate_packetNormal j) (coordinatePacketTransverse j)
    (coordinatePacketTransverse_reflect j) _ g.1 g.2 hx hX hY

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
