module

public import NonzeroQFT.InsertionPointOrbit
public import NonzeroQFT.InsertionOSPointBound
public import NonzeroQFT.InsertionSubspace
public import NonzeroQFT.InsertionSpectrumTail

/-! The self-adjoint zero-radius insertion and its real-vector cutoff estimate,
§7.1–7.2 of the rotation audit. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open Filter Set OsterwalderSchraderAxiom
open scoped Topology

private structure PointIndex (i : Fin 3) where
  size : ℕ
  x : Config 2 size
  positive : ∀ a, 0 < x a i
  injective : Function.Injective x

private theorem exists_point_clearance {i : Fin 3} {k : ℕ} {x : Config 2 k}
    (hx : ∀ a, 0 < x a i) (hinj : Function.Injective x) :
    ∃ r > (0 : ℝ), (∀ a, r ≤ x a i) ∧ (∀ a b, a ≠ b → r ≤ dist (x a) (x b)) := by
  have htime : ∀ᶠ r : ℝ in 𝓝 0, ∀ a, r ≤ x a i :=
    eventually_all.mpr fun a => (eventually_lt_nhds (hx a)).mono fun _ h => h.le
  have hsep : ∀ᶠ r : ℝ in 𝓝 0, ∀ a b, a ≠ b → r ≤ dist (x a) (x b) := by
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro b
    by_cases h : a = b
    · exact .of_forall fun _ hab => (hab h).elim
    · exact (eventually_lt_nhds (dist_pos.mpr (hinj.ne h))).mono fun _ hr _ => hr.le
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, h⟩ := (hpos.and ((htime.and hsep).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))).exists
  exact ⟨r, hr, h⟩

variable {μ : FieldLaw} {M : MomentDistribution} {K : CorrelationKernel}
variable {i : Fin 3} {t : ℝ}

/-- A self-adjoint realization of the point insertion at spacing t, acting on
every real separated point word and its entire insertion chain in the same OS
Hilbert space. -/
structure PointInsertion (OS : Datum μ (coordinateFieldMirror i))
    (hM : RepresentsFieldMoments μ M) (hK : HasMeasurableSeparatedDensity M K)
    (hc : ∀ n, ContinuousOn (K n) {x | Function.Injective x}) (ht : 0 < t) where
  operator : Hilbert OS →ₗ.[ℂ] Hilbert OS
  selfAdjoint : IsSelfAdjoint operator
  graph_orbit : ∀ {k : ℕ} (x : Config 2 k) (hx : ∀ j, 0 < x j i) (hxi : Function.Injective x)
    (n : ℕ), (pointOrbit OS hM hK hc ht x hx hxi n,
      pointOrbit OS hM hK hc ht x hx hxi (n+1)) ∈ operator.graph

/-- The uniform power bound (A35) on every separated real point orbit. -/
def PointOrbitMomentBound
    (hM : RepresentsFieldMoments μ M) (hK : HasMeasurableSeparatedDensity M K)
    (hc : ∀ n, ContinuousOn (K n) {x | Function.Injective x}) : Prop :=
    ∃ (C : ℝ) (D : ℕ → ℝ → ℝ), 0 < C ∧ (∀ k r, 0 < D k r) ∧
      ∀ t : ℝ, ∀ ht : 0 < t, ∃ B : ℝ, 1 ≤ B ∧ B ≤ C * (1+t⁻¹^3) ∧
      ∀ (i : Fin 3) (OS : Datum μ (coordinateFieldMirror i)) (k : ℕ) (x : Config 2 k)
        (hx : ∀ j, 0 < x j i) (hxi : Function.Injective x) (r : ℝ), 0 < r →
        (∀ j, r ≤ x j i) → (∀ j l, j ≠ l → r ≤ dist (x j) (x l)) → ∀ n : ℕ,
        ‖pointOrbit OS hM hK hc ht x hx hxi n‖^2 ≤
          D k r * (1+(n:ℝ))^(2*k) * (B * Real.log (Real.exp 1 + n))^n

/-- The two-point envelope controls the powers of the zero-radius insertion on
real point words with the spacing and separation constants of (A35). -/
theorem exists_pointOrbit_bound_of_envelope {ν : CriticalState} {p : NormalizationProbe} {a : ℕ → ℝ}
    (hm : ProbeMomentsConverge ν.val p a μ) (ha : ∀ j, 0 < a j) (henv : HasTwoPointEnvelope μ)
    (hM : RepresentsFieldMoments μ M) (hK : HasMeasurableSeparatedDensity M K)
    (hc : ∀ n, ContinuousOn (K n) {x | Function.Injective x}) :
    PointOrbitMomentBound hM hK hc := by
  obtain ⟨C,D,hC,hD,h⟩ := exists_smear_pow_tuple_bound_of_envelope hm ha henv
  refine ⟨C,D,hC,hD,?_⟩
  intro t ht
  obtain ⟨B,hB,hBt,hb⟩ := h t ht
  refine ⟨B,hB,hBt,?_⟩
  intro i OS k x hx hxi r hr htime hsep n
  apply norm_sq_pointOrbit_le_of_smeared_bound OS hM hK hc ht x hx hxi n hr
  intro ε hε hεt f hf
  simpa only [add_comm (n : ℝ) 1] using hb i OS k x r hr htime hsep ε hε hεt f hf n

/-- The selected infrared estimate supplies the two-point envelope in (A35). -/
theorem exists_pointOrbit_bound {ν : CriticalState} {scale : ℕ → ℕ}
    (hm : ProbeMomentsConverge ν.val selectionProbe (inverseScale scale) μ)
    (hscale : StrictMono scale) (hp : ∀ j, 0 < scale j) (hIR : SelectionSlidingInfrared ν)
    (hM : RepresentsFieldMoments μ M) (hK : HasMeasurableSeparatedDensity M K)
    (hc : ∀ n, ContinuousOn (K n) {x | Function.Injective x}) :
    PointOrbitMomentBound hM hK hc :=
  exists_pointOrbit_bound_of_envelope hm (fun j => inv_pos.mpr (Nat.cast_pos.mpr (hp j)))
    (hm.hasTwoPointEnvelope_of_slidingInfrared hscale hp hIR) hM hK hc

/-- The uniform real-point truncation estimate (A36), including its operator
on the complete coordinate OS space and the ordering of the constants. -/
def PointInsertionCutoffEstimate (hM : RepresentsFieldMoments μ M)
    (hK : HasMeasurableSeparatedDensity M K)
    (hc : ∀ n, ContinuousOn (K n) {x | Function.Injective x}) : Prop :=
    ∃ (C : ℝ) (q₀ : ℕ → ℝ → ℝ), 0 < C ∧ (∀ k r, 0 < q₀ k r) ∧
      ∀ t : ℝ, ∀ ht : 0 < t, ∃ B : ℝ, 1 ≤ B ∧ B ≤ C * (1+t⁻¹^3) ∧
      ∀ (i : Fin 3) (OS : Datum μ (coordinateFieldMirror i)), ∃ A : PointInsertion OS hM hK hc ht,
      ∀ (k : ℕ) (x : Config 2 k) (hx : ∀ j, 0 < x j i) (hxi : Function.Injective x)
        (r : ℝ), 0 < r → (∀ j, r ≤ x j i) → (∀ j l, j ≠ l → r ≤ dist (x j) (x l)) →
        ∀ R : ℝ, 0 ≤ R → q₀ k r ≤ R^2/B →
        ‖pointOrbit OS hM hK hc ht x hx hxi 1 -
          NonzeroQFT.insertionSpectralCutoff A.selfAdjoint R (pointOrbit OS hM hK hc ht x hx hxi 0)‖ ≤
          Real.sqrt B * Real.exp (-(Real.log 2 / 2) * Real.exp (R^2/(16*B)))

set_option maxHeartbeats 600000 in
/-- Every real orbit has the genuine bounded spectral cutoff (A36), with the
threshold uniform in spacing, orientation, and the positions of the separated
cluster. A single self-adjoint operator works for every order of the cluster. -/
theorem exists_pointInsertion_cutoff_of_envelope {ν : CriticalState} {p : NormalizationProbe} {a : ℕ → ℝ}
    (hm : ProbeMomentsConverge ν.val p a μ) (ha : ∀ j, 0 < a j) (henv : HasTwoPointEnvelope μ)
    (hM : RepresentsFieldMoments μ M) (hK : HasMeasurableSeparatedDensity M K)
    (hc : ∀ n, ContinuousOn (K n) {x | Function.Injective x}) :
    PointInsertionCutoffEstimate hM hK hc := by
  obtain ⟨C,D,hC,_,hb⟩ := exists_pointOrbit_bound_of_envelope hm ha henv hM hK hc
  choose q₀ hq₀ htail using fun k r => NonzeroQFT.insertionSpectralCutoff_tail (D k r) k
  refine ⟨C,q₀,hC,hq₀,?_⟩
  intro t ht
  obtain ⟨B,hB,hBt,hbound⟩ := hb t ht
  refine ⟨B,hB,hBt,?_⟩
  intro i OS
  let v (p : PointIndex i) := pointOrbit OS hM hK hc ht p.x p.positive p.injective
  have hsym (p q : PointIndex i) (n m : ℕ) :
      inner ℂ (v p (n+1)) (v q m) = inner ℂ (v p n) (v q (m+1)) :=
    inner_pointOrbit_succ_left OS hM hK hc ht p.x p.positive p.injective q.x q.positive q.injective n m
  obtain ⟨op,hsa,hgraph,_⟩ := NonzeroQFT.exists_selfAdjoint_insertion_on_orbit_span v hsym (fun p => by
    obtain ⟨r,hr,htime,hsep⟩ := exists_point_clearance p.positive p.injective
    exact ⟨D p.size r, B, p.size, zero_le_one.trans hB,
      hbound i OS p.size p.x p.positive p.injective r hr htime hsep⟩)
  let A : PointInsertion OS hM hK hc ht :=
    ⟨op, hsa, fun {k} x hx hxi n => hgraph (⟨k,x,hx,hxi⟩ : PointIndex i) n⟩
  refine ⟨A,?_⟩
  intro k x hx hxi r hr htime hsep R hR hq
  exact htail k r A.operator A.selfAdjoint _ (A.graph_orbit x hx hxi) B R
    (zero_lt_one.trans_le hB) hR hq (hbound i OS k x hx hxi r hr htime hsep)

/-- The selected infrared estimate supplies the envelope for the real-point
spectral cutoff (A36). -/
theorem exists_pointInsertion_cutoff {ν : CriticalState} {scale : ℕ → ℕ}
    (hm : ProbeMomentsConverge ν.val selectionProbe (inverseScale scale) μ)
    (hscale : StrictMono scale) (hp : ∀ j, 0 < scale j) (hIR : SelectionSlidingInfrared ν)
    (hM : RepresentsFieldMoments μ M) (hK : HasMeasurableSeparatedDensity M K)
    (hc : ∀ n, ContinuousOn (K n) {x | Function.Injective x}) :
    PointInsertionCutoffEstimate hM hK hc :=
  exists_pointInsertion_cutoff_of_envelope hm (fun j => inv_pos.mpr (Nat.cast_pos.mpr (hp j)))
    (hm.hasTwoPointEnvelope_of_slidingInfrared hscale hp hIR) hM hK hc

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
