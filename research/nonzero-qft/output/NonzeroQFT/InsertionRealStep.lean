module

public import NonzeroQFT.InsertionRealMidpoint
public import NonzeroQFT.InsertionRealFrame

/-!
# A real step in the ordered product

The unbounded midpoint insertion comes first on a real suffix vector. A forward
translation then moves its new midpoint and all of the old points by the same
physical displacement. The tuple records the new point first.
-/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open OsterwalderSchraderAxiom Set
open scoped Topology

variable (ν : CriticalState) (p : NormalizationProbe) {a : ℕ → ℝ} {μ : FieldLaw}
    (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a) (hm : ProbeMomentsConverge ν p a μ)
    (i : Fin 3)

local notation "D" => datum_of_tangent ν p ha hw hm (coordinateFieldMirror i)
local notation "axis" => (Pi.single i 1 : Point 2)
local notation "Q" => tangentTranslationOperator ν p ha hw hm i

variable {M : MomentDistribution} {K : CorrelationKernel}
    (hM : RepresentsFieldMoments μ M) (hK : HasMeasurableSeparatedDensity M K)
    (hc : ∀ n, ContinuousOn (K n) {z | Function.Injective z}) {t : ℝ} (ht : 0 < t)

/-- The real translation after a single midpoint insertion adds `d` to the midpoint
and adds both the time step and `d` to each previously present point. -/
theorem isPointWord_translate_pointOrbit_one {k : ℕ} (x : Config 2 k)
    (hx : ∀ j, 0 < x j i) (hxi : Function.Injective x) (d : Point 2) (hd : 0 ≤ d i) :
    IsPointWord D (Fin.cons ((t/2) • axis + d) (fun j => x j + t • axis + d))
      (Q (twoPointTubeCoordinates i (fun b => (d b : ℂ)))
        (pointOrbit D hM hK hc ht x hx hxi 1)) := by
  let z : Config 2 (k + 1) := Fin.cons ((t/2) • axis) (fun j => x j + t • axis)
  have hz : ∀ j, 0 < (coordinateFieldMirror i).level (z j) := by
    refine Fin.cases ?_ (fun a => ?_)
    · change 0 < ((t/2) • axis) i
      simpa using half_pos ht
    · change 0 < (x _ + t • axis) i
      simpa using add_pos (hx a) ht
  have h := isPointWord_tangentTranslationOperator_physical ν p ha hw hm i d hd hz
    (isPointWord_pointOrbit_one_cons D hM hK hc ht x hx hxi)
  convert h using 1
  funext j
  exact Fin.cases rfl (fun _ => rfl) j

/-- One exact uncut step of the ordered product on a specified input and output
point vector. The intermediate vector is the first power orbit of the input tuple. -/
theorem pointInsertion_real_step {k : ℕ} (A : PointInsertion D hM hK hc ht)
    (x : Config 2 k) (hx : ∀ j, 0 < x j i) (hxi : Function.Injective x)
    (d : Point 2) (hd : 0 ≤ d i) {X Y : Hilbert D} (hX : IsPointWord D x X)
    (hY : IsPointWord D (Fin.cons ((t/2) • axis + d) (fun j => x j + t • axis + d)) Y) :
    (X, pointOrbit D hM hK hc ht x hx hxi 1) ∈ A.operator.graph ∧
      Q (twoPointTubeCoordinates i (fun b => (d b : ℂ))) (pointOrbit D hM hK hc ht x hx hxi 1) = Y := by
  refine ⟨?_, (isPointWord_translate_pointOrbit_one ν p ha hw hm i hM hK hc ht x hx hxi d hd).eq hY ?_⟩
  · rw [hX.eq (isPointWord_pointOrbit_zero D hM hK hc ht x hx hxi) hx]
    exact A.graph_orbit x hx hxi 0
  · refine Fin.cases ?_ (fun a => ?_)
    · change 0 < ((t/2) • axis + d) i
      simpa using add_pos_of_pos_of_nonneg (half_pos ht) hd
    · change 0 < (x _ + t • axis + d) i
      simpa using add_pos_of_pos_of_nonneg (add_pos (hx a) ht) hd

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
