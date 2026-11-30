module

public import NonzeroQFT.InsertionPointMoment
public import NonzeroQFT.InsertionPointProbe
public import Mathlib.Analysis.InnerProductSpace.Continuous

/-! Strong limits of positive-time point words from the separated moment density. -/

@[expose] public section
noncomputable section

namespace NonzeroQFT

open Filter
open scoped Topology InnerProductSpace

/-- A joint Gram limit over a nontrivial filter gives a strong Hilbert-space limit. -/
theorem exists_tendsto_of_tendsto_gram {𝕜 ι H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {l : Filter ι} [l.NeBot]
    {v : ι → H} {c : 𝕜}
    (h : Tendsto (fun p : ι × ι => ⟪v p.1, v p.2⟫_𝕜) (l ×ˢ l) (𝓝 c)) :
    ∃ x : H, Tendsto v l (𝓝 x) ∧ ⟪x, x⟫_𝕜 = c := by
  have hdiag : Tendsto (fun i => ⟪v i, v i⟫_𝕜) l (𝓝 c) :=
    h.comp (tendsto_id.prodMk tendsto_id)
  have hself : Tendsto (fun i => ‖v i‖ ^ 2) l (𝓝 (RCLike.re c)) := by
    simpa only [Function.comp_def, inner_self_eq_norm_sq] using
      (RCLike.continuous_re.tendsto c).comp hdiag
  have hcross : Tendsto (fun p : ι × ι => RCLike.re ⟪v p.1, v p.2⟫_𝕜)
      (l ×ˢ l) (𝓝 (RCLike.re c)) :=
    (RCLike.continuous_re.tendsto c).comp h
  have hsq : Tendsto (fun p : ι × ι => dist (v p.1) (v p.2) ^ 2) (l ×ˢ l) (𝓝 0) := by
    have hlimit : RCLike.re c - 2 * RCLike.re c + RCLike.re c = 0 := by ring
    rw [← hlimit]
    simpa only [dist_eq_norm, norm_sub_sq (𝕜 := 𝕜), Function.comp_def] using
      (((hself.comp tendsto_fst).sub (hcross.const_mul 2)).add (hself.comp tendsto_snd))
  have hdist : Tendsto (fun p : ι × ι => dist (v p.1) (v p.2)) (l ×ˢ l) (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsq
  have hcauchy : Cauchy (l.map v) :=
    cauchy_map_iff'.2 (tendsto_uniformity_iff_dist_tendsto_zero.2 hdist)
  obtain ⟨x, hx⟩ := cauchy_map_iff_exists_tendsto.mp hcauchy
  exact ⟨x, hx, tendsto_nhds_unique (hx.inner hx) hdiag⟩

end NonzeroQFT

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open Filter OsterwalderSchraderAxiom
open scoped Topology InnerProductSpace

variable {μ : FieldLaw} {m : FieldMirror} {M : MomentDistribution} {K : CorrelationKernel}

/-- The Gram entry tends to the value of the continuous separated moment density
at the reflected center tuple. The two bump families and all their radii can vary
independently. -/
theorem tendsto_inner_wordOfProbes_of_unitBumpAt
    (D : Datum μ m) (hM : RepresentsFieldMoments μ M) (hK : HasMeasurableSeparatedDensity M K)
    {k l : ℕ} {x : Config 2 k} {y : Config 2 l}
    (hsep : Function.Injective (Fin.append (fun i => m.reflect.symm (x i)) y))
    (hcont : ContinuousAt (K (k + l)) (Fin.append (fun i => m.reflect.symm (x i)) y))
    {ι κ : Type*} {F : Filter ι} {G : Filter κ}
    (f : ι → Fin k → Probe m) (g : κ → Fin l → Probe m)
    (r : ι → Fin k → ℝ) (s : κ → Fin l → ℝ)
    (hr : ∀ i, Tendsto (fun a => r a i) F (𝓝 0))
    (hs : ∀ j, Tendsto (fun b => s b j) G (𝓝 0))
    (hf : ∀ᶠ a in F, ∀ i, IsUnitBumpAt (f a i).val (x i) (r a i))
    (hg : ∀ᶠ b in G, ∀ j, IsUnitBumpAt (g b j).val (y j) (s b j)) :
    Tendsto (fun p : ι × κ =>
      ⟪(word D (wordOfProbes (f p.1)) : Hilbert D),
        (word D (wordOfProbes (g p.2)) : Hilbert D)⟫_ℂ) (F ×ˢ G)
      (𝓝 (K (k + l) (Fin.append (fun i => m.reflect.symm (x i)) y) : ℂ)) := by
  let a (p : ι × κ) := Fin.append (fun i => m.reflectTest (f p.1 i).val) (fun j => (g p.2 j).val)
  let ρ (p : ι × κ) := Fin.append (fun i => ‖m.reflect.symm.toContinuousLinearMap‖ * r p.1 i) (s p.2)
  have hρ : ∀ j, Tendsto (fun p => ρ p j) (F ×ˢ G) (𝓝 0) := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_)
    · simpa only [ρ, Fin.append_left, mul_zero, Function.comp_def] using
        (((hr i).comp tendsto_fst).const_mul ‖m.reflect.symm.toContinuousLinearMap‖)
    · simpa only [ρ, Fin.append_right, Function.comp_def] using (hs j).comp tendsto_snd
  have ha : ∀ᶠ p in F ×ˢ G, ∀ j,
      IsUnitBumpAt (a p j) (Fin.append (fun i => m.reflect.symm (x i)) y j) (ρ p j) := by
    filter_upwards [tendsto_fst.eventually hf, tendsto_snd.eventually hg] with p hp hq
    refine Fin.addCases (fun i => ?_) (fun j => ?_)
    · simpa only [a, ρ, Fin.append_left] using (hp i).reflectTest m
    · simpa only [a, ρ, Fin.append_right] using hq j
  have h := (Complex.continuous_ofReal.tendsto _).comp
    (tendsto_mixedMoment_of_unitBumpAt hM hK hsep hcont a ρ hρ ha)
  simpa only [Function.comp_def, a, inner_wordOfProbes] using h

/-- A family of mollified positive-time words converges strongly in the OS Hilbert space. -/
theorem exists_tendsto_wordOfProbes_of_unitBumpAt
    (D : Datum μ m) (hM : RepresentsFieldMoments μ M) (hK : HasMeasurableSeparatedDensity M K)
    {k : ℕ} {x : Config 2 k}
    (hsep : Function.Injective (Fin.append (fun i => m.reflect.symm (x i)) x))
    (hcont : ContinuousAt (K (k + k)) (Fin.append (fun i => m.reflect.symm (x i)) x))
    {ι : Type*} {F : Filter ι} [F.NeBot]
    (f : ι → Fin k → Probe m) (r : ι → Fin k → ℝ)
    (hr : ∀ i, Tendsto (fun a => r a i) F (𝓝 0))
    (hf : ∀ᶠ a in F, ∀ i, IsUnitBumpAt (f a i).val (x i) (r a i)) :
    ∃ v : Hilbert D, Tendsto (fun a => (word D (wordOfProbes (f a)) : Hilbert D)) F (𝓝 v) ∧
      ⟪v, v⟫_ℂ = (K (k + k) (Fin.append (fun i => m.reflect.symm (x i)) x) : ℂ) :=
  NonzeroQFT.exists_tendsto_of_tendsto_gram
    (tendsto_inner_wordOfProbes_of_unitBumpAt D hM hK hsep hcont f f r r hr hr hf hf)

/-- At strictly positive, separated centers the point-word vector exists and is
independent of the shrinking unit-mass probes used to approximate it. -/
theorem exists_pointWord
    (D : Datum μ m) (hM : RepresentsFieldMoments μ M) (hK : HasMeasurableSeparatedDensity M K)
    {k : ℕ} {x : Config 2 k} (hx : ∀ i, 0 < m.level (x i))
    (hsep : Function.Injective (Fin.append (fun i => m.reflect.symm (x i)) x))
    (hcont : ContinuousAt (K (k + k)) (Fin.append (fun i => m.reflect.symm (x i)) x)) :
    ∃ v : Hilbert D,
      ⟪v, v⟫_ℂ = (K (k + k) (Fin.append (fun i => m.reflect.symm (x i)) x) : ℂ) ∧
      ∀ {ι : Type*} {F : Filter ι} [F.NeBot] (f : ι → Fin k → Probe m)
        (r : ι → Fin k → ℝ),
        (∀ i, Tendsto (fun a => r a i) F (𝓝 0)) →
        (∀ᶠ a in F, ∀ i, IsUnitBumpAt (f a i).val (x i) (r a i)) →
        Tendsto (fun a => (word D (wordOfProbes (f a)) : Hilbert D)) F (𝓝 v) := by
  obtain ⟨R, hR, hpositive⟩ := m.exists_positive_center_radius x hx
  let ε (n : ℕ) := R * (1 / 2 : ℝ) ^ n
  have hε (n : ℕ) : 0 < ε n := mul_pos hR (pow_pos (by norm_num) n)
  have hεR (n : ℕ) : ε n ≤ R :=
    mul_le_of_le_one_right hR.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hε₀ : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul R
  let f (n : ℕ) (i : Fin k) : Probe m :=
    Probe.ofUnitBumpAt (isUnitBumpAt_unitBumpTest (x i) (ε n) (hε n))
      (fun y hy => hpositive i y (Metric.closedBall_subset_closedBall (hεR n) hy))
  have hf (n : ℕ) (i : Fin k) : IsUnitBumpAt (f n i).val (x i) (ε n) :=
    isUnitBumpAt_unitBumpTest (x i) (ε n) (hε n)
  obtain ⟨v, hv, hvv⟩ := exists_tendsto_wordOfProbes_of_unitBumpAt D hM hK hsep hcont
    f (fun n _ => ε n) (fun _ => hε₀) (Eventually.of_forall hf)
  refine ⟨v, hvv, fun {ι} {F} _ g s hs hg => ?_⟩
  obtain ⟨w, hw, hww⟩ :=
    exists_tendsto_wordOfProbes_of_unitBumpAt D hM hK hsep hcont g s hs hg
  have hvw : ⟪v, w⟫_ℂ = (K (k + k) (Fin.append (fun i => m.reflect.symm (x i)) x) : ℂ) :=
    tendsto_nhds_unique ((hv.comp tendsto_fst).inner (hw.comp tendsto_snd))
      (tendsto_inner_wordOfProbes_of_unitBumpAt D hM hK hsep hcont
        f g (fun n _ => ε n) s (fun _ => hε₀) hs (Eventually.of_forall hf) hg)
  have hdist : ‖v - w‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ) v,
      ← inner_self_eq_norm_sq (𝕜 := ℂ) w, hvv, hww, hvw]
    ring
  have heq : v = w := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdist))
  exact heq ▸ hw

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
