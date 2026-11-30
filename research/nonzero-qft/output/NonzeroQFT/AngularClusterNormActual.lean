module

public import NonzeroQFT.OrderedProductActual
public import NonzeroQFT.AngularClusterNorm

/-! The endpoint cluster orbits of the actual critical tangent. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Complex InsertionOS OsterwalderSchraderAxiom Set
open scoped ComplexConjugate

/-- One holomorphic ordered point map gives both endpoint orbits of the split.
Both orbits use the same joint distribution and the same point-insertion data. -/
theorem IsProbeTangent.exists_angularClusterOrbitPair_of_pointInsertionCutoff
    {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    {M : MomentDistribution} (hM : RepresentsFieldMoments μ M)
    (hK : HasMeasurableSeparatedDensity M (separatedMollifiedDensity μ))
    (hcut : PointInsertionCutoffEstimate hM hK ht.continuousOn_separatedMollifiedDensity)
    {n : ℕ} {i j : Fin 3} (OS : Datum μ (coordinateFieldMirror i)) (hij : i ≠ j)
    (S : AngularOrderedSplit (n + 1)) {r γ : ℝ} (hr : 0 < r) (hγ : 0 < γ)
    (hs : ∀ α ∈ Icc (-r) r, AngularClusterMargin i γ (S.leftAt i j α) ∧
      AngularClusterMargin i γ (S.rightAt i j α))
    (hprev : SeparatedKernelPlaneInvariant (mollifiedDensity μ) (2 * (n + 1))) :
    Nonempty (AngularClusterOrbit OS i j hij S.left r × AngularClusterOrbit OS i j hij S.right r) := by
  have hp (a : ℕ) : 0 < N a := Nat.cast_pos.mp (inv_pos.mp (ht.1.1 a))
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hp
  have hm := ht.probeMomentsConverge (hw.uniformProbeMomentBounds ht.1.1)
  obtain ⟨V, hV, htrace⟩ := exists_tangent_holomorphicOrderedPoint ν selectionProbe ht.1 hw hm i hM hK
    ht.continuousOn_separatedMollifiedDensity hcut n
  have hprev' : SeparatedKernelPlaneInvariant (separatedMollifiedDensity μ) ((n + 1) + (n + 1)) := by
    simpa only [two_mul] using hprev.separatedMollifiedDensity
  exact ⟨angularClusterOrbitPair_of_orderedPoint OS hM hK (ht.continuousOn_separatedMollifiedDensity _)
    hprev' hij V hV htrace S hr hγ hs⟩

/-- At a selected tangent, choose shared moment and cutoff data together with
both endpoint orbits for the prescribed split and angular window. -/
theorem IsProbeTangent.exists_angularClusterOrbitPair
    {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ) (hN : StrictMono N)
    (hp : ∀ a, 0 < N a) (hIR : SelectionSlidingInfrared ν)
    {n : ℕ} {i j : Fin 3} (OS : Datum μ (coordinateFieldMirror i)) (hij : i ≠ j)
    (S : AngularOrderedSplit (n + 1)) {r γ : ℝ} (hr : 0 < r) (hγ : 0 < γ)
    (hs : ∀ α ∈ Icc (-r) r, AngularClusterMargin i γ (S.leftAt i j α) ∧
      AngularClusterMargin i γ (S.rightAt i j α))
    (hprev : SeparatedKernelPlaneInvariant (mollifiedDensity μ) (2 * (n + 1))) :
    ∃ (M : MomentDistribution) (hM : RepresentsFieldMoments μ M)
      (hK : HasMeasurableSeparatedDensity M (separatedMollifiedDensity μ)),
      PointInsertionCutoffEstimate hM hK ht.continuousOn_separatedMollifiedDensity ∧
      Nonempty (AngularClusterOrbit OS i j hij S.left r × AngularClusterOrbit OS i j hij S.right r) := by
  obtain ⟨M, hM, hK, hcut⟩ := ht.exists_pointInsertionCutoff hN hp hIR
  exact ⟨M, hM, hK, hcut,
    ht.exists_angularClusterOrbitPair_of_pointInsertionCutoff hM hK hcut OS hij S hr hγ hs hprev⟩

/-- A sorted configuration has an angular window with common link and endpoint
clearance and a common bound on the two endpoint vectors at all imaginary heights. -/
theorem IsProbeTangent.exists_sorted_cluster_endpoint_bound
    {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    {M : MomentDistribution} (hM : RepresentsFieldMoments μ M)
    (hK : HasMeasurableSeparatedDensity M (separatedMollifiedDensity μ))
    (hcut : PointInsertionCutoffEstimate hM hK ht.continuousOn_separatedMollifiedDensity)
    {n : ℕ} {i j : Fin 3} (OS : Datum μ (coordinateFieldMirror i)) (hij : i ≠ j)
    (x : Config 2 (2 * (n + 1) + 2)) (hx : StrictMono (fun a => x a i))
    (hprev : SeparatedKernelPlaneInvariant (mollifiedDensity μ) (2 * (n + 1))) :
    let S := angularOrderedSplit i x
    ∃ (r γ : ℝ) (L : AngularClusterOrbit OS i j hij S.left r)
      (R : AngularClusterOrbit OS i j hij S.right r) (C : ℝ),
      0 < r ∧ 0 < γ ∧ 1 ≤ C ∧
      (∀ α ∈ Icc (-r) r, (∀ a, γ ≤ S.linkAt i j α a i) ∧
        AngularClusterMargin i γ (S.leftAt i j α) ∧
        AngularClusterMargin i γ (S.rightAt i j α) ∧
        ∀ t ≤ γ, AngularClusterMargin i γ (S.linkedLeft i j α t) ∧
          AngularClusterMargin i γ (S.linkedRight i j α t)) ∧
      ∀ z : ℂ, |z.re| ≤ r / 2 → ‖L.value (-conj z)‖ ≤ C ∧ ‖R.value z‖ ≤ C := by
  let S := angularOrderedSplit i x
  obtain ⟨r, γ, hr, hγ, hmargin⟩ := exists_angularOrderedSplit_margin hij hx
  obtain ⟨⟨L, R⟩⟩ := ht.exists_angularClusterOrbitPair_of_pointInsertionCutoff
    hM hK hcut OS hij S hr hγ (fun α hα => ⟨(hmargin α hα).2.1, (hmargin α hα).2.2.1⟩) hprev
  obtain ⟨C, hC, hbound⟩ := AngularClusterOrbit.exists_pair_window_bound S L R (half_lt_self hr)
  exact ⟨r, γ, L, R, C, hr, hγ, hC, hmargin, hbound⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
