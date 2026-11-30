module

public import NonzeroQFT.AngularPhysicalBoundsData
public import NonzeroQFT.AngularClusterNormData
public import NonzeroQFT.AngularMiddleTail

/-! The three physical links, two lower-order endpoint vectors and the midpoint
spectral cutoff satisfy (A45) and (A46) with one real window and height-independent
constants. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open NonzeroQFT Complex Set OsterwalderSchraderAxiom
open scoped ComplexConjugate Topology

variable (ν : CriticalState) (p : NormalizationProbe) {a : ℕ → ℝ} {μ : FieldLaw}
    (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a) (hm : ProbeMomentsConverge ν p a μ)
    (i j : Fin 3)
local notation "D" => datum_of_tangent ν p ha hw hm (coordinateFieldMirror i)

/-- Geometric clearance of the middle split on a closed window, including the
endpoints after absorbing either outside translation on the real boundary. -/
def AngularPhysicalMargin {k : ℕ} (S : AngularOrderedSplit k) (i j : Fin 3)
    (r γ : ℝ) : Prop :=
  ∀ α ∈ Icc (-r) r, (∀ l, γ ≤ S.linkAt i j α l i) ∧
    AngularClusterMargin i γ (S.leftAt i j α) ∧ AngularClusterMargin i γ (S.rightAt i j α) ∧
    ∀ s ≤ γ, AngularClusterMargin i γ (S.linkedLeft i j α s) ∧
      AngularClusterMargin i γ (S.linkedRight i j α s)

private theorem open_endpointStrip (r : ℝ) : IsOpen (angularVerticalStrip 0 r) :=
  isOpen_lt ((Complex.continuous_re.sub continuous_const).abs) continuous_const

/-- Choose the common spectral threshold and endpoint bound before choosing
the height. At that height the actual bounded insertions and translations then
satisfy every operator estimate in the signed rectangle argument. -/
theorem exists_angularPhysical_operatorWindow
    {M : MomentDistribution} {K : CorrelationKernel}
    {hM : RepresentsFieldMoments μ M} {hK : HasMeasurableSeparatedDensity M K}
    {hc : ∀ n, ContinuousOn (K n) {x | Function.Injective x}}
    (hest : PointInsertionCutoffEstimate hM hK hc) {k : ℕ} (S : AngularOrderedSplit k)
    (hij : i ≠ j) {r γ w t₀ : ℝ} (hw' : w < r) (hγ : 0 < γ)
    (ht₀ : 0 < t₀) (ht₀γ : t₀ ≤ γ/2)
    (hmargin : AngularPhysicalMargin S i j r γ)
    (L : AngularClusterOrbit D i j hij S.left r) (R : AngularClusterOrbit D i j hij S.right r) :
    ∃ (C q M₀ : ℝ), 0 < C ∧ 0 < q ∧ 1 ≤ M₀ ∧
      ∀ b : ℝ, 0 ≤ b → ∃ B : ℝ, 1 ≤ B ∧ B ≤ C * (1 + (angularHeightDelay t₀ b)⁻¹^3) ∧
      ∃ A : PointInsertion D hM hK hc (angularHeightDelay_pos ht₀ b),
        AngularOperatorWindow L.value R.value
          (angularOrderedLinkOperator ν p ha hw hm i j S (angularHeightDelay t₀ b))
          (fun n => insertionSpectralCutoff A.selfAdjoint (angularCutoffRadius q (Real.log 2/2) B n))
          w (b+1) q (Real.log 2/2) B M₀ := by
  obtain ⟨C,q₀,hC,hq₀,hselect⟩ := hest.exists_cutoffBound
  obtain ⟨M₀,hM₀,hendpoint⟩ := AngularClusterOrbit.exists_pair_window_bound S L R hw'
  refine ⟨C,q₀ k γ,M₀,hC,hq₀ _ _,hM₀,?_⟩
  intro b hb
  let t := angularHeightDelay t₀ b
  have ht : 0 < t := angularHeightDelay_pos ht₀ b
  have htγ : t ≤ γ := (angularHeightDelay_le ht₀.le (by linarith : 0 ≤ b+1)).trans
    (ht₀γ.trans (half_le_self hγ.le))
  obtain ⟨B,hB,hBt,hA⟩ := hselect t ht
  obtain ⟨A,hcut⟩ := hA i D
  refine ⟨B,hB,hBt,A,?_⟩
  constructor
  · exact fun n => insertionSpectralCutoff_isSelfAdjoint A.selfAdjoint
      (by exact (Real.sqrt_nonneg B).trans (angularCutoffRadius_ge_sqrt _ _ (zero_le_one.trans hB) n))
  · exact fun n => norm_insertionSpectralCutoff_le A.selfAdjoint
      ((Real.sqrt_nonneg B).trans (angularCutoffRadius_ge_sqrt _ _ (zero_le_one.trans hB) n))
  · intro z hz him
    have hrz : |z.re| < r := hz.trans_lt hw'
    have hzr : z ∈ angularVerticalStrip 0 r := by simpa using hrz
    have hzl : -conj z ∈ angularVerticalStrip 0 r := by simpa using hrz
    exact ⟨L.holomorphic.differentiableAt ((open_endpointStrip r).mem_nhds hzl),
      R.holomorphic.differentiableAt ((open_endpointStrip r).mem_nhds hzr),
      fun l => differentiableAt_angularOrderedLinkOperator_height ν p ha hw hm i j S hij l
        hγ ht₀.le ht₀γ ((hmargin z.re (abs_le.mp hrz.le)).1 l) him⟩
  · exact norm_angularOrderedLinkOperator_le_one ν p ha hw hm i j S t
  · exact hendpoint
  · intro n x hx
    have hxr : |x| < r := hx.trans_lt hw'
    exact norm_sub_dyadic_angularOrderedLinkOperator ν p ha hw hm i j hcut
      (zero_lt_one.trans_le hB) S hij hγ htγ (hmargin _ (abs_le.mp hxr.le)) le_rfl
      (by simpa only [conj_ofReal] using L.left_realTrace S x hxr) (R.right_realTrace S x hxr) n

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
