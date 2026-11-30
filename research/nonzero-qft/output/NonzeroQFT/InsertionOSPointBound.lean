module

public import NonzeroQFT.InsertionBound
public import NonzeroQFT.InsertionEndpointGeometry
public import NonzeroQFT.InsertionOS
public import NonzeroQFT.InsertionPointProbe

/-! The uniform power norm bound (A35) for real, smoothed point clusters in the
actual positive-time Hilbert space. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open OsterwalderSchraderAxiom MeasureTheory

/-- All smearing radii, centers, orders and coordinate normals share the same
spacing and separation factors in the bound on powers of the actual insertion.
Every endpoint probe can have its own profile. The zero-length word is included. -/
abbrev SmearWordBound (μ : FieldLaw) : Prop :=
  ∃ (C : ℝ) (D : ℕ → ℝ → ℝ), 0 < C ∧ (∀ k r, 0 < D k r) ∧
    ∀ t : ℝ, ∀ ht : 0 < t, ∃ B : ℝ, 1 ≤ B ∧ B ≤ C * (1 + t⁻¹ ^ 3) ∧
    ∀ (i : Fin 3) (OS : Datum μ (coordinateFieldMirror i)) (u : Word (coordinateFieldMirror i))
      (p : Fin u.length → Point 2) (r η ε : ℝ), 0 < r →
      η ≤ r/4 → (∀ j, IsUnitBumpAt (u.get j).val (p j) η) →
      (∀ j, r ≤ p j i) → (∀ j k, j ≠ k → r ≤ dist (p j) (p k)) →
      ∀ (hε : 0 < ε) (hεt : ε < t/8) (N : ℕ),
      ‖(smear OS ht hε hεt ^ N) (word OS u)‖^2 ≤
        D u.length r * ((N : ℝ)+1)^(2*u.length) * (B * Real.log (Real.exp 1 + N))^N

/-- The two-point envelope and positive-mesh moment convergence give the word estimate (A35). -/
theorem exists_smear_pow_word_bound_of_envelope {ν : CriticalState} {p : NormalizationProbe}
    {a : ℕ → ℝ} {μ : FieldLaw} (hm : ProbeMomentsConverge ν.val p a μ)
    (ha : ∀ j, 0 < a j) (henv : HasTwoPointEnvelope μ) : SmearWordBound μ := by
  obtain ⟨C,D,hC,hD,h⟩ := hm.exists_insertion_chain_bound_of_envelope ha henv
  refine ⟨C, fun k r => D k (r/2), hC, fun k r => hD k _, ?_⟩
  intro t ht
  obtain ⟨B,hB,hBt,hchain⟩ := h t ht
  refine ⟨B,hB,hBt,?_⟩
  intro i OS u p r η ε hr hη hu htime hpair hε hεt N
  let b := midpointProbe i ht hε hεt
  let v : Point 2 := Pi.single i 1
  let hv := coordinate_isForwardNormal i
  have hb := midpointProbe_isUnitBumpAt i ht hε hεt
  let F := chainTest hv ht.le b u N
  have hf := chainTest_exists_isUnitBumpAt i ht.le b hb u N p hu
  have hn : ∀ a x, 0 ≤ F a x := by
    intro a x
    obtain ⟨_,_,hf'⟩ := hf a
    exact hf'.nonneg _
  have hbound := hchain N u.length (r/2) (half_pos hr) F F (chainEmbedding N u.length)
    (((1/2 - (N : ℝ)) * t) • v) v ε (by simp [v, Pi.norm_single]) hεt.le
    (chainTest_isUnitBumpAt hv ht.le b u N (coordinateFieldMirror_reflect_isometry i) hb)
    (fun a => by obtain ⟨_,_,hf'⟩ := hf a; exact hf'.hasCompactSupport)
    (fun a x => (abs_of_nonneg (hn a x)).le)
    (fun a => by obtain ⟨_,_,hf'⟩ := hf a; exact hf'.mass)
    (fun a ha c hc x y hx hy =>
      chainTest_endpoint_separated i ht hεt hr hη b hb u N p hu htime hpair ha hc hx hy)
  rw [smear_pow_word_norm_sq]
  exact (le_abs_self _).trans hbound

/-- Specialization to the sliding infrared bound along a strictly increasing sequence of scales. -/
theorem exists_smear_pow_word_bound {ν : CriticalState} {scale : ℕ → ℕ} {μ : FieldLaw}
    (hm : ProbeMomentsConverge ν.val selectionProbe (inverseScale scale) μ)
    (hscale : StrictMono scale) (hp : ∀ j, 0 < scale j) (hIR : SelectionSlidingInfrared ν) :
    SmearWordBound μ :=
  exists_smear_pow_word_bound_of_envelope hm (fun j => inv_pos.mpr (Nat.cast_pos.mpr (hp j)))
    (hm.hasTwoPointEnvelope_of_slidingInfrared hscale hp hIR)

/-- Tuple-indexed version of the OS estimate, convenient for taking point limits
with independently chosen smoothing profiles. -/
abbrev SmearTupleBound (μ : FieldLaw) : Prop :=
  ∃ (C : ℝ) (D : ℕ → ℝ → ℝ), 0 < C ∧ (∀ k r, 0 < D k r) ∧
    ∀ t : ℝ, ∀ ht : 0 < t, ∃ B : ℝ, 1 ≤ B ∧ B ≤ C * (1 + t⁻¹ ^ 3) ∧
    ∀ (i : Fin 3) (OS : Datum μ (coordinateFieldMirror i)) (k : ℕ)
      (x : Config 2 k) (r : ℝ), 0 < r → (∀ j, r ≤ x j i) →
      (∀ j l, j ≠ l → r ≤ dist (x j) (x l)) →
      ∀ (ε : ℝ) (hε : 0 < ε) (hεt : ε < t/8) (f : Fin k → Probe (coordinateFieldMirror i)),
      (∀ j, IsUnitBumpAt (f j).val (x j) (r/4)) → ∀ N : ℕ,
      ‖(smear OS ht hε hεt ^ N) (word OS (wordOfProbes f))‖^2 ≤
        D k r * ((N : ℝ)+1)^(2*k) * (B * Real.log (Real.exp 1 + N))^N

/-- The two-point envelope and positive-mesh moment convergence give the tuple estimate (A35). -/
theorem exists_smear_pow_tuple_bound_of_envelope {ν : CriticalState} {p : NormalizationProbe}
    {a : ℕ → ℝ} {μ : FieldLaw} (hm : ProbeMomentsConverge ν.val p a μ)
    (ha : ∀ j, 0 < a j) (henv : HasTwoPointEnvelope μ) : SmearTupleBound μ := by
  obtain ⟨C,D,hC,hD,h⟩ := exists_smear_pow_word_bound_of_envelope hm ha henv
  refine ⟨C,D,hC,hD,?_⟩
  intro t ht
  obtain ⟨B,hB,hBt,hbound⟩ := h t ht
  refine ⟨B,hB,hBt,?_⟩
  intro i OS k x r hr htime hsep ε hε hεt f hf N
  let u := wordOfProbes f
  have hu : u.length = k := List.length_ofFn
  let e : Fin u.length ≃ Fin k := finCongr hu
  have hget (j : Fin u.length) : u.get j = f (e j) := List.get_ofFn f j
  have hs (j : Fin u.length) : IsUnitBumpAt (u.get j).val (x (e j)) (r/4) := by
    rw [hget]; exact hf _
  have hN := hbound i OS u (fun j => x (e j)) r (r/4) ε hr le_rfl hs
    (fun j => htime _) (fun j l hjl => hsep _ _ (e.injective.ne hjl)) hε hεt N
  simpa only [hu] using hN

/-- Specialization to the sliding infrared bound along a strictly increasing sequence of scales. -/
theorem exists_smear_pow_tuple_bound {ν : CriticalState} {scale : ℕ → ℕ} {μ : FieldLaw}
    (hm : ProbeMomentsConverge ν.val selectionProbe (inverseScale scale) μ)
    (hscale : StrictMono scale) (hp : ∀ j, 0 < scale j) (hIR : SelectionSlidingInfrared ν) :
    SmearTupleBound μ :=
  exists_smear_pow_tuple_bound_of_envelope hm (fun j => inv_pos.mpr (Nat.cast_pos.mpr (hp j)))
    (hm.hasTwoPointEnvelope_of_slidingInfrared hscale hp hIR)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
