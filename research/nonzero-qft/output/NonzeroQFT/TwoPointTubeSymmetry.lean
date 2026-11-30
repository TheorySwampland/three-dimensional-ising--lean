module

public import NonzeroQFT.TwoPointTubeTrace
public import NonzeroQFT.TwoPointTubeGeometry
public import NonzeroQFT.SpectralPacketOrbit
public import NonzeroQFT.RegularityNativeMirror

import NonzeroQFT.OSWeightedLimit
import NonzeroQFT.MomentWeighted
import NonzeroQFT.WickGrowth

/-! The native lattice symmetries and translations of the canonical two-point trace. -/

@[expose] public section

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory OsterwalderSchraderAxiom
open scoped Topology

/-- The canonical two-point representative inherits reflection symmetry from
the field law, using the mass-one convergence for both reflected smearings. -/
theorem IsProbeTangent.mollifiedDensity_twoPoint_reflect {ν : CriticalState} {N : ℕ → ℕ}
    {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    (m : FieldMirror) (hm : Isometry m.reflect) {x : Config 2 2} (hx : Function.Injective x) :
    mollifiedDensity μ 2 (fun j => m.reflect (x j)) = mollifiedDensity μ 2 x := by
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let f (n : ℕ) (i : Fin 2) := unitBumpTest (x i) (r n) (hr n)
  have hf (n : ℕ) (i : Fin 2) : IsUnitBumpAt (f n i) (x i) (r n) :=
    isUnitBumpAt_unitBumpTest _ _ _
  have hleft := ht.tendsto_unitBumpMoment_twoPoint (m.reflect.injective.comp hx) r hr
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n i => m.reflectTest (f n i))
    (fun n i => (hf n i).reflect_of_isometry hm)
  have hright := ht.tendsto_unitBumpMoment_twoPoint hx r hr tendsto_one_div_add_atTop_nhds_zero_nat f hf
  have hpos (j : ℕ) : 0 < N j := Nat.cast_pos.mp (inv_pos.mp (ht.1.1 j))
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hpos
  have hM := ht.probeMomentsConverge (hw.uniformProbeMomentBounds ht.1.1)
  exact tendsto_nhds_unique hleft (hright.congr fun n =>
    (m.tangent_mixedMoment_reflect ν.property ht.1.1 hM (f n)).symm)

/-- Translation invariance passes to the separated canonical two-point representative. -/
theorem IsProbeTangent.mollifiedDensity_twoPoint_translate {ν : CriticalState} {N : ℕ → ℕ}
    {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    {x : Config 2 2} (hx : Function.Injective x) (w : Point 2) :
    mollifiedDensity μ 2 (fun j => x j + w) = mollifiedDensity μ 2 x := by
  have hx' : Function.Injective (fun j => x j + w) := fun _ _ h => hx (add_right_cancel h)
  exact tendsto_nhds_unique (ht.tendsto_mollifiedMoment_twoPoint hx')
    ((ht.tendsto_mollifiedMoment_twoPoint hx).congr fun r =>
      (mollifiedMoment_translate ht.translationInvariantMoments_reciprocalMesh x w r r.2).symm)

/-- The coordinate-plane quarter turn is the native diagonal reflection followed
by the first-axis reflection. -/
theorem planeRotation_quarterTurn_eq_reflect {i j : Fin 3} (hij : i ≠ j) (x : Point 2) :
    (planeRotation i j (Real.pi / 2)).mulVec x =
      (coordinateFieldMirror i).reflect ((diagonalFieldMirror i j hij).reflect x) := by
  ext k
  rcases eq_or_ne k i with rfl | hi
  · simp [planeRotation, coordinatePlaneRotation_mulVec_left hij,
      coordinateFieldMirror_reflect_apply, diagonalFieldMirror_reflect_apply]
  rcases eq_or_ne k j with rfl | hj
  · simp [planeRotation, coordinatePlaneRotation_mulVec_right hij,
      coordinateFieldMirror_reflect_apply, diagonalFieldMirror_reflect_apply, hij.symm]
  · simp [planeRotation, coordinatePlaneRotation_mulVec_other hi hj,
      coordinateFieldMirror_reflect_apply, diagonalFieldMirror_reflect_apply,
      Equiv.swap_apply_of_ne_of_ne hi hj, hi]

/-- The canonical separated pair is invariant under a lattice quarter turn. -/
theorem IsProbeTangent.mollifiedDensity_twoPoint_quarterTurn {ν : CriticalState} {N : ℕ → ℕ}
    {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (fun a => (N a : ℝ)⁻¹) μ)
    {i j : Fin 3} (hij : i ≠ j) {x : Config 2 2} (hx : Function.Injective x) :
    mollifiedDensity μ 2 (fun k => (planeRotation i j (Real.pi / 2)).mulVec (x k)) =
      mollifiedDensity μ 2 x := by
  rw [show (fun k => (planeRotation i j (Real.pi / 2)).mulVec (x k)) =
      (fun k => (coordinateFieldMirror i).reflect ((diagonalFieldMirror i j hij).reflect (x k))) from
    funext fun k => planeRotation_quarterTurn_eq_reflect hij (x k)]
  have hleft := ht.mollifiedDensity_twoPoint_reflect (coordinateFieldMirror i)
    (coordinateFieldMirror_reflect_isometry i) ((diagonalFieldMirror i j hij).reflect.injective.comp hx)
  exact hleft.trans (ht.mollifiedDensity_twoPoint_reflect (diagonalFieldMirror i j hij)
    (diagonalFieldMirror_reflect_isometry i j hij) hx)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
