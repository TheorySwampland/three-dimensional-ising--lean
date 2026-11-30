module

public import NonzeroQFT.InsertionDense
public import NonzeroQFT.InsertionPointOperator
import NonzeroQFT.InsertionAnalyticClosure

/-! Uniqueness of the point insertion on the full OS Hilbert space. -/

@[expose] public section
noncomputable section

namespace NonzeroQFT

open Set

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Two self-adjoint realizations of the same total family of insertion orbits
coincide whenever the orbit growth makes the generating vectors entire. -/
theorem selfAdjoint_insertion_eq_of_orbits (v : ι → ℕ → H)
    (hdense : Dense (Submodule.span ℂ (range fun i => v i 0) : Set H))
    (hgrowth : ∀ i, ∃ (D B : ℝ) (k : ℕ), 0 ≤ B ∧ ∀ n,
      ‖v i n‖ ^ 2 ≤ D * (1 + (n : ℝ)) ^ (2 * k) * (B * Real.log (Real.exp 1 + n)) ^ n)
    {A A' : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hA' : IsSelfAdjoint A')
    (horbit : ∀ i n, (v i n, v i (n + 1)) ∈ A.graph)
    (horbit' : ∀ i n, (v i n, v i (n + 1)) ∈ A'.graph) : A = A' := by
  let G : Submodule ℂ (H × H) := Submodule.span ℂ (range fun p : ι × ℕ => (v p.1 p.2, v p.1 (p.2 + 1)))
  have hGA : G ≤ A.graph := Submodule.span_le.mpr (by rintro _ ⟨⟨i, n⟩, rfl⟩; exact horbit i n)
  have hGA' : G ≤ A'.graph := Submodule.span_le.mpr (by rintro _ ⟨⟨i, n⟩, rfl⟩; exact horbit' i n)
  have hzero (p : H × H) (hp : p ∈ G) (hx : p.1 = 0) : p.2 = 0 := by
    obtain ⟨u, hu, hAu⟩ := A.mem_graph_iff.mp (hGA hp)
    have hu₀ : u = 0 := Subtype.ext (hu.trans hx)
    rw [← hAu, hu₀]
    exact map_zero A.toFun
  let T := G.toLinearPMap
  have hTgraph : T.graph = G := G.toLinearPMap_graph_eq hzero
  have hTA : T ≤ A := LinearPMap.le_of_le_graph (hTgraph.symm ▸ hGA)
  have hTA' : T ≤ A' := LinearPMap.le_of_le_graph (hTgraph.symm ▸ hGA')
  have hsymA := LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hA] at hsymA
  have hsymT : T.IsFormalAdjoint T := by
    intro x y
    have hx := A.mem_graph_iff.mp (LinearPMap.le_graph_of_le hTA (T.mem_graph x))
    have hy := A.mem_graph_iff.mp (LinearPMap.le_graph_of_le hTA (T.mem_graph y))
    obtain ⟨x', hx, hTx⟩ := hx
    obtain ⟨y', hy, hTy⟩ := hy
    simpa only [hx, hy, hTx, hTy] using (hsymA x' y')
  have hT : IsSelfAdjoint T.closure := by
    apply insertion_isSelfAdjoint_closure_of_moment_bound hsymT hdense
    rintro _ ⟨i, rfl⟩
    have hpair (n : ℕ) : (v i n, v i (n + 1)) ∈ T.graph :=
      hTgraph ▸ Submodule.subset_span ⟨(i, n), rfl⟩
    choose u hu hu' using fun n => T.mem_graph_iff.mp (hpair n)
    refine ⟨u, hu 0, fun n => (hu' n).trans (hu (n + 1)).symm, ?_⟩
    simpa only [hu] using hgrowth i
  exact (insertion_selfAdjoint_extension_unique hT hA hTA).trans
    (insertion_selfAdjoint_extension_unique hT hA' hTA').symm

end NonzeroQFT

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open MeasureTheory OsterwalderSchraderAxiom Set

variable {μ : FieldLaw} {M : MomentDistribution} {K : CorrelationKernel}
variable {i : Fin 3} {t : ℝ}

private abbrev PositivePointIndex (i : Fin 3) :=
  {p : Σ k : ℕ, Config 2 k // Function.Injective p.2 ∧ ∀ j, 0 < p.2 j i}

/-- Any two self-adjoint point insertions with the contact-free selected-field
orbits are equal on the whole Hilbert space. -/
theorem PointInsertion.eq_of_selected {ν : CriticalState} {scale : ℕ → ℕ}
    (hm : ProbeMomentsConverge ν.val selectionProbe (inverseScale scale) μ)
    (hscale : StrictMono scale) (hp : ∀ j, 0 < scale j) (hIR : SelectionSlidingInfrared ν)
    {OS : Datum μ (coordinateFieldMirror i)}
    {hM : RepresentsFieldMoments μ M} {hK : HasMeasurableSeparatedDensity M K}
    {hc : ∀ n, ContinuousOn (K n) {x | Function.Injective x}} {ht : 0 < t}
    (hmeasure : ∀ n, ∃ ρ : Measure (Config 2 n), RepresentsJointMeasure M n ρ ∧
      ρ (coincidenceLocus 2 n) = 0)
    (A A' : PointInsertion OS hM hK hc ht) : A = A' := by
  classical
  let orbit (p : PositivePointIndex i) := pointOrbit OS hM hK hc ht p.val.2 p.property.2 p.property.1
  let V (k : ℕ) (x : Config 2 k) : Hilbert OS :=
    if h : Function.Injective x ∧ (∀ j, 0 < x j i) then orbit ⟨⟨k, x⟩, h⟩ 0 else 0
  have hV (k : ℕ) (x : Config 2 k) (hx : Function.Injective x) (hxpos : ∀ j, 0 < x j i) :
      IsPointWord OS x (V k x) := by
    simpa only [V, dite_eq_left (And.intro hx hxpos), orbit] using
      isPointWord_pointOrbit_zero OS hM hK hc ht x hxpos hx
  have hset : (range fun p : PositivePointIndex i => orbit p 0) = separatedPointWords OS V := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.val.1, p.val.2, p.property.1, p.property.2, by simp [V, p.property]⟩
    · rintro ⟨k, y, hy, hypos, rfl⟩
      change ∀ j, 0 < y j i at hypos
      exact ⟨⟨⟨k, y⟩, hy, hypos⟩, by simp only [V, dite_eq_left (And.intro hy hypos)]⟩
  have hdense : Dense (Submodule.span ℂ (range fun p : PositivePointIndex i => orbit p 0) : Set (Hilbert OS)) := by
    rw [hset]
    exact dense_span_separatedPointWords OS hM (coordinate_packetNormal i) hmeasure V hV
  obtain ⟨_, D, _, _, hbound⟩ := exists_pointOrbit_bound hm hscale hp hIR hM hK hc
  obtain ⟨B, hB, _, hbound⟩ := hbound t ht
  have hgrowth (p : PositivePointIndex i) : ∃ (D B : ℝ) (k : ℕ), 0 ≤ B ∧ ∀ n,
      ‖orbit p n‖ ^ 2 ≤ D * (1 + (n : ℝ)) ^ (2 * k) * (B * Real.log (Real.exp 1 + n)) ^ n := by
    obtain ⟨r₁, hr₁, htime⟩ := exists_pos_le_finite p.property.2
    obtain ⟨r₂, hr₂, hsep⟩ := exists_pos_mem_separationClosed p.property.1
    let r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    exact ⟨D p.val.1 r, B, p.val.1, zero_le_one.trans hB, fun n => hbound i OS p.val.1 p.val.2
      p.property.2 p.property.1 r hr (fun j => (min_le_left ..).trans (htime j))
      (fun j l hjl => (min_le_right ..).trans (by simpa only [dist_eq_norm] using hsep j l hjl)) n⟩
  have heq : A.operator = A'.operator := NonzeroQFT.selfAdjoint_insertion_eq_of_orbits orbit hdense hgrowth
    A.selfAdjoint A'.selfAdjoint (fun p => A.graph_orbit p.val.2 p.property.2 p.property.1)
    (fun p => A'.graph_orbit p.val.2 p.property.2 p.property.1)
  cases A
  cases A'
  cases heq
  rfl

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
