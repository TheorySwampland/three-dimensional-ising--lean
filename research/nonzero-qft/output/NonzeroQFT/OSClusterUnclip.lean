module

public import NonzeroQFT.OSMomentClip

/-! Clustering of bounded clipped products implies clustering of the original field moments. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory ConstructiveQFT.OsterwalderSchraderAxiom
open scoped Topology BoundedContinuousFunction

private theorem mixedMoment_translate {μ : FieldLaw} {M : MomentDistribution}
    (hrep : RepresentsFieldMoments μ M) (heuc : IsEuclideanInvariant M)
    {n : ℕ} (f : Fin n → RealTest) (v : Point 2) :
    mixedMoment μ (fun i => (f i).compSubConstCLM ℝ v) = mixedMoment μ f := by
  obtain ⟨F, hF⟩ := exists_realTensor n f
  obtain ⟨G, hG⟩ := exists_realTensor n (fun i => (f i).compSubConstCLM ℝ v)
  have h := heuc n 1 (-v) (by simp) F G (fun x => by
    rw [hF, hG]
    simp [sub_eq_add_neg])
  rw [hrep.apply_realTensor hG, hrep.apply_realTensor hF] at h
  exact Complex.ofReal_injective h

private theorem append_translated_clippingBound {μ : FieldLaw} {M : MomentDistribution}
    (hrep : RepresentsFieldMoments μ M) (heuc : IsEuclideanInvariant M)
    {n m : ℕ} (f : Fin n → RealTest) (g : Fin m → RealTest) (v : Point 2) :
    clippingMomentBound μ (Fin.append f (fun i => (g i).compSubConstCLM ℝ v)) =
      clippingMomentBound μ (Fin.append f g) := by
  unfold clippingMomentBound
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, integral_pow_translate hrep heuc]

private theorem clippedFieldProduct_append {n m : ℕ} (f : Fin n → RealTest)
    (g : Fin m → RealTest) (B : ℝ) (ω : TemperedField) :
    clippedFieldProduct B (Fin.append f g) ω = clippedFieldProduct B f ω * clippedFieldProduct B g ω := by
  simp only [clippedFieldProduct, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

/-- Removing the scalar clips in a covariance costs at most a constant divided by
the clip level, uniformly in the relative translation of the two test families. -/
theorem exists_uniform_clippedMomentCovariance_error {μ : FieldLaw} {M : MomentDistribution}
    (hrep : RepresentsFieldMoments μ M) (heuc : IsEuclideanInvariant M)
    {n m : ℕ} (f : Fin n → RealTest) (g : Fin m → RealTest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : ℝ, 1 ≤ B → ∀ v : Point 2,
      |mixedMomentCovariance μ f g v - clippedMomentCovariance μ B f g v| ≤ C / B := by
  let Dx := clippingMomentBound μ f
  let Dy := clippingMomentBound μ g
  let Dxy := clippingMomentBound μ (Fin.append f g)
  let mx := mixedMoment μ f
  let my := mixedMoment μ g
  have hx0 : 0 ≤ Dx := clippingMomentBound_nonneg μ f
  have hy0 : 0 ≤ Dy := clippingMomentBound_nonneg μ g
  have hxy0 : 0 ≤ Dxy := clippingMomentBound_nonneg μ (Fin.append f g)
  refine ⟨Dxy + Dx * |my| + (|mx| + Dx) * Dy, by positivity, ?_⟩
  intro B hB v
  let gv := fun i => (g i).compSubConstCLM ℝ v
  let xy := mixedMoment μ (Fin.append f gv)
  let cx := ∫ ω, clippedFieldProduct B f ω ∂μ.toMeasure
  let cy := ∫ ω, clippedFieldProduct B gv ω ∂μ.toMeasure
  let cxy := ∫ ω, clippedFieldProduct B (Fin.append f gv) ω ∂μ.toMeasure
  have hmy : mixedMoment μ gv = my := mixedMoment_translate hrep heuc g v
  have h₁ : |mx - cx| ≤ Dx / B := abs_mixedMoment_sub_clipped_le hrep f hB
  have h₂ : |my - cy| ≤ Dy / B := by
    have h := abs_mixedMoment_sub_clipped_le hrep gv hB
    rwa [hmy, show clippingMomentBound μ gv = Dy from
      clippingMomentBound_translate hrep heuc g (fun _ => v)] at h
  have h₃ : |xy - cxy| ≤ Dxy / B := by
    have h := abs_mixedMoment_sub_clipped_le hrep (Fin.append f gv) hB
    rwa [append_translated_clippingBound hrep heuc f g v] at h
  have hcx : |cx| ≤ |mx| + Dx := by
    calc
      |cx| = |mx - (mx - cx)| := by ring_nf
      _ ≤ |mx| + |mx - cx| := abs_sub _ _
      _ ≤ _ := add_le_add le_rfl (h₁.trans (div_le_self hx0 hB))
  have hcv : clippedMomentCovariance μ B f g v = cxy - cx * cy := by
    simp only [clippedMomentCovariance, cxy, cx, cy, gv, clippedFieldProduct_append]
  have hmv : mixedMomentCovariance μ f g v = xy - mx * my := by
    change xy - mx * mixedMoment μ gv = _
    rw [hmy]
  rw [hcv, hmv, show (xy - mx * my) - (cxy - cx * cy) =
    (xy - cxy) - ((mx - cx) * my + cx * (my - cy)) by ring]
  calc
    _ ≤ |xy - cxy| + (|mx - cx| * |my| + |cx| * |my - cy|) := by
      simpa only [abs_mul] using (abs_sub _ _).trans
        (add_le_add le_rfl (abs_add_le ((mx - cx) * my) (cx * (my - cy))))
    _ ≤ Dxy / B + ((Dx / B) * |my| + (|mx| + Dx) * (Dy / B)) :=
      add_le_add h₃ (add_le_add (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
        (mul_le_mul hcx h₂ (abs_nonneg _) (by positivity)))
    _ = _ := by ring

private def boundedClipFieldProduct {n : ℕ} {B : ℝ} (hB : 0 ≤ B) (f : Fin n → RealTest) :
    TemperedField →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨clippedFieldProduct B f, continuous_clippedFieldProduct B f⟩ (2 * B ^ n) (by
      intro x y
      change |clippedFieldProduct B f x - clippedFieldProduct B f y| ≤ 2 * B ^ n
      have h := add_le_add (abs_clippedFieldProduct_le hB f x) (abs_clippedFieldProduct_le hB f y)
      exact (abs_sub _ _).trans (by linarith))

/-- The clipped covariance is continuous under weak convergence of probability laws. -/
theorem tendsto_clippedMomentCovariance {laws : ℕ → FieldLaw} {μ : FieldLaw}
    (h : Tendsto laws atTop (𝓝 μ)) {B : ℝ} (hB : 0 ≤ B) {n m : ℕ}
    (f : Fin n → RealTest) (g : Fin m → RealTest) (v : Point 2) :
    Tendsto (fun j => clippedMomentCovariance (laws j) B f g v) atTop
      (𝓝 (clippedMomentCovariance μ B f g v)) := by
  let X := boundedClipFieldProduct hB f
  let Y := boundedClipFieldProduct hB (fun i => (g i).compSubConstCLM ℝ v)
  have hw := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
  exact (hw (X * Y)).sub ((hw X).mul (hw Y))

/-- Cutoff clustering of bounded clipped products and weak and moment convergence
give clustering of the original products. The cutoff threshold may depend on the
translation. The clipping level and separation radius work for all translations. -/
theorem ClippedProbeProductClustering.probeProductClustering
    {ν : ProbabilityMeasure SpinConfiguration} {p : NormalizationProbe} {a : ℕ → ℝ}
    {μ : FieldLaw} {M : MomentDistribution} (hc : ClippedProbeProductClustering ν p a)
    (ht : IsProbeTangent ν p a μ) (hm : ProbeMomentsConverge ν p a μ)
    (hrep : RepresentsFieldMoments μ M) (heuc : IsEuclideanInvariant M) :
    ProbeProductClustering ν p a := by
  intro n m f g hf hg ε hε
  obtain ⟨C, hC, herr⟩ := exists_uniform_clippedMomentCovariance_error hrep heuc f g
  let B := 1 + 4 * C / ε
  have hB : 1 ≤ B := le_add_of_nonneg_right (div_nonneg (by positivity) hε.le)
  have hBpos : 0 < B := by linarith
  have hsmall : C / B ≤ ε / 4 := by
    apply (div_le_iff₀ hBpos).mpr
    dsimp [B]
    field_simp
    nlinarith
  obtain ⟨R, hR, hb⟩ := hc n m f g hf hg B hB (ε / 4) (by positivity)
  refine ⟨R, hR, fun v hv hvR => ?_⟩
  have hcvg := tendsto_clippedMomentCovariance ht.2 hBpos.le f g v
  have hclip : |clippedMomentCovariance μ B f g v| ≤ ε / 4 :=
    le_of_tendsto ((continuous_abs.tendsto _).comp hcvg) (hb v hv hvR)
  have hraw : |mixedMomentCovariance μ f g v| ≤ ε / 2 := by
    have htri := abs_add_le (mixedMomentCovariance μ f g v - clippedMomentCovariance μ B f g v)
      (clippedMomentCovariance μ B f g v)
    rw [sub_add_cancel] at htri
    linarith [(herr B hB v).trans hsmall]
  let gv := fun i => (g i).compSubConstCLM ℝ v
  have hlim : Tendsto (fun j => mixedMomentCovariance (probeFieldLaw ν p (a j)) f g v)
      atTop (𝓝 (mixedMomentCovariance μ f g v)) :=
    (hm (n + m) (Fin.append f gv)).2.2.sub ((hm n f).2.2.mul (hm m gv).2.2)
  exact (((continuous_abs.tendsto _).comp hlim).eventually_lt_const
    (hraw.trans_lt (by linarith))).mono fun j hj => hj.le

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
