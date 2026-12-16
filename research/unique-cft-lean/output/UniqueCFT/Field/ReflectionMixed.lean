module

public import UniqueCFT.Field.ReflectionBump
public import UniqueCFT.Field.ReflectionMixedCore

/-! Cauchy–Schwarz for finite linear combinations of positive-time
point words against another, possibly different, positive-time word.
Only distinctness within each word is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter Metric QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror unitBumpTest isUnitBumpAt_unitBumpTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {n k l : ℕ}

/-- A real Gram entry between a k-point and an l-point word. -/
def reflectedPointPair (K : CorrelationKernel) (x : Config 2 k) (y : Config 2 l) : ℝ :=
  K (k + l) (Fin.append (fun i => timeReflection 2 (x i)) y)

private def pointBump (x : Config 2 k) (r : Set.Ioi (0 : ℝ)) (i : Fin k) : RealTest :=
  unitBumpTest (x i) r r.property

private theorem eventually_positive {x : Config 2 k} (hx : ∀ i, 0 < x i 0) :
    ∀ᶠ r : Set.Ioi (0 : ℝ) in atBot, ∀ i, ∀ u ∈ closedBall (x i) (r : ℝ), 0 < u 0 := by
  obtain ⟨δ, hδ, hroom⟩ := (coordinateFieldMirror 0).exists_positive_center_radius x hx
  filter_upwards [eventually_le_atBot (⟨δ, hδ⟩ : Set.Ioi (0 : ℝ))] with r hr
  exact fun i u hu => hroom i u (closedBall_subset_closedBall hr hu)

/-- Different summands may share points. Repeated times within a word
are also allowed as long as the spacetime points themselves are distinct. -/
theorem reflected_point_sum_sq_le (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (x : Fin n → Config 2 k) (c : Fin n → ℝ)
    (y : Config 2 l) (hx : ∀ i t, 0 < x i t 0) (hy : ∀ t, 0 < y t 0)
    (hi : ∀ i, Function.Injective (x i)) (hj : Function.Injective y) :
    (∑ i, c i * reflectedPointPair K (x i) y) ^ 2 ≤
      (∑ i, ∑ j, c i * c j * reflectedPointPair K (x i) (x j)) * reflectedPointPair K y y := by
  let m := coordinateFieldMirror 0
  let A := fun r i j => reflectedWordPair μ m (pointBump (x i) r) (pointBump (x j) r)
  let b := fun r i => reflectedWordPair μ m (pointBump (x i) r) (pointBump y r)
  let d := fun r => reflectedWordPair μ m (pointBump y r) (pointBump y r)
  have ha (i j) : Tendsto (fun r => A r i j) atBot (𝓝 (reflectedPointPair K (x i) (x j))) :=
    tendsto_reflected_moment hK (hx i) (hx j) (hi i) (hi j)
  have hb (i) : Tendsto (fun r => b r i) atBot (𝓝 (reflectedPointPair K (x i) y)) :=
    tendsto_reflected_moment hK (hx i) hy (hi i) hj
  have hd : Tendsto d atBot (𝓝 (reflectedPointPair K y y)) :=
    tendsto_reflected_moment hK hy hy hj hj
  refine le_of_tendsto_of_tendsto ((tendsto_finsetSum _ fun i _ =>
    (hb i).const_mul (c i)).pow 2)
    ((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (ha i j).const_mul (c i * c j)).mul hd) ?_
  filter_upwards [eventually_all.mpr fun i => eventually_positive (hx i),
    eventually_positive hy] with r hr hs
  let f : Fin n → Fin k → Probe m := fun i j =>
    Probe.ofUnitBumpAt (isUnitBumpAt_unitBumpTest (x i j) r r.property) (hr i j)
  let g : Fin l → Probe m := fun j =>
    Probe.ofUnitBumpAt (isUnitBumpAt_unitBumpTest (y j) r r.property) (hs j)
  exact reflected_word_sum_sq_le (os_datum_of_limit hμ m) f c g

/-- The mixed degree one–three bound uses just a reflected two-point
quadratic form and a single six-point value. -/
theorem reflected_one_three_sq_le (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (x : Fin n → Point 2) (c : Fin n → ℝ)
    (y : Fin 3 → Point 2) (hx : ∀ i, 0 < x i 0) (hy : ∀ j, 0 < y j 0)
    (hi : Function.Injective y) :
    (∑ i, c i * K 4 ![timeReflection 2 (x i), y 0, y 1, y 2]) ^ 2 ≤
      (∑ i, ∑ j, c i * c j * K 2 ![timeReflection 2 (x i), x j]) *
        K 6 ![timeReflection 2 (y 0), timeReflection 2 (y 1), timeReflection 2 (y 2),
          y 0, y 1, y 2] := by
  let z := fun i (_ : Fin 1) => x i
  have h4 (i : Fin n) :
      reflectedPointPair K (z i) y = K 4 ![timeReflection 2 (x i), y 0, y 1, y 2] := by
    apply congrArg (K 4)
    funext j
    fin_cases j <;> rfl
  have h2 (i j : Fin n) :
      reflectedPointPair K (z i) (z j) = K 2 ![timeReflection 2 (x i), x j] := by
    apply congrArg (K 2)
    funext t
    fin_cases t <;> rfl
  have h6 : reflectedPointPair K y y =
      K 6 ![timeReflection 2 (y 0), timeReflection 2 (y 1), timeReflection 2 (y 2),
        y 0, y 1, y 2] := by
    apply congrArg (K 6)
    funext t
    fin_cases t <;> rfl
  simpa only [h4, h2, h6] using reflected_point_sum_sq_le hμ hK z c y
    (fun i _ => hx i) hy (fun _ => Function.injective_of_subsingleton _) hi

end UniqueCFT
end
