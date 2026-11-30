module

public import NonzeroQFT.AngularClusterNorm
public import NonzeroQFT.OrderedProductMoment
import NonzeroQFT.CurrentStep
import NonzeroQFT.Moment
import NonzeroQFT.MomentWeighted
import NonzeroQFT.WickGrowth

/-! The full scalar moment on a vertical angular strip about an ordered configuration. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open NonzeroQFT OsterwalderSchraderAxiom Set Filter InsertionOS
open scoped Topology

/-- A positive, strictly time-ordered cluster has a uniform time margin over a
closed real angular interval about the given configuration. -/
theorem exists_angularClusterMargin_planeConfigRotation
    {n : ℕ} {i j : Fin 3} (hij : i ≠ j) (Y : Config 2 (n + 1))
    (horder : StrictMono (fun a => Y a i)) (hfirst : 0 < Y 0 i) :
    ∃ r γ : ℝ, 0 < r ∧ 0 < γ ∧ ∀ α ∈ Icc (-r) r,
      AngularClusterMargin i γ (planeConfigRotation i j hij α Y) := by
  let f (a : Fin (n + 1)) (α : ℝ) := planeConfigRotation i j hij α Y a i
  have hcont (a : Fin (n + 1)) : Continuous (f a) := by
    simp only [f, planeConfigRotation, rotationConfigEquiv_apply, planeRotation,
      coordinatePlaneRotation_mulVec_left hij]
    fun_prop
  have hzero (a : Fin (n + 1)) : f a 0 = Y a i := by
    simp only [f, planeConfigRotation, rotationConfigEquiv_apply, planeRotation_zero hij,
      Matrix.one_mulVec]
  have hnear {g : ℝ → ℝ} (hg : Continuous g) (hg0 : 0 < g 0) :
      ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)), z.2 ≤ g z.1 := by
    have hU : IsOpen {z : ℝ × ℝ | z.2 < g z.1} :=
      isOpen_lt continuous_snd (hg.comp continuous_fst)
    have he : ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)), z.2 < g z.1 := hU.mem_nhds hg0
    exact he.mono fun _ hz => le_of_lt hz
  have ht : ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)), ∀ a, z.2 ≤ f a z.1 :=
    eventually_all.mpr fun a => hnear (hcont a)
      (by rw [hzero]; exact hfirst.trans_le (horder.monotone (Fin.zero_le _)))
  have hgap : ∀ᶠ z : ℝ × ℝ in 𝓝 ((0 : ℝ), (0 : ℝ)),
      ∀ a b, a < b → z.2 ≤ f b z.1 - f a z.1 := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases hab : a < b
    · have hpos : 0 < (f b - f a) 0 := by
        change 0 < f b 0 - f a 0
        rw [hzero, hzero]
        exact sub_pos.mpr (horder hab)
      exact (hnear ((hcont b).sub (hcont a)) hpos).mono fun _ hz _ => hz
    · exact Eventually.of_forall fun _ hc => (hab hc).elim
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (ht.and hgap)
  refine ⟨δ / 2, δ / 2, half_pos hδ, half_pos hδ, fun α hα => ?_⟩
  have hαball : (α, δ / 2) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_of_pos (half_pos hδ)]
    exact max_lt ((abs_le.mpr hα).trans_lt (half_lt_self hδ)) (half_lt_self hδ)
  exact hball hαball

/-- Pull the ordered scalar moment back along complex plane rotation. A common
real translation may be used to place the initial tuple in a positive time frame. -/
theorem exists_angularMiddleProfile_of_orderedMoment {μ : FieldLaw} {n : ℕ}
    {i j : Fin 3} (hij : i ≠ j) (hT : TranslationInvariantMoments μ)
    (x : Config 2 (n + 1)) (shift : Point 2)
    {r γ : ℝ} (hγ : 0 < γ)
    (hmargin : ∀ α : ℝ, |α| < r →
      AngularClusterMargin i γ (planeConfigRotation i j hij α (fun a => x a + shift)))
    (V : (Fin (n + 1) → Fin 3 → ℂ) → ℂ)
    (hV : DifferentiableOn ℂ V (orderedPointTube n 0))
    (htrace : ∀ x : Fin (n + 1) → Fin 3 → ℝ,
      (fun a b => (x a b : ℂ)) ∈ orderedPointTube n 0 →
      V (fun a b => (x a b : ℂ)) =
        (separatedMollifiedDensity μ (n + 1) (fun a => orderedPhysicalPoint i (x a)) : ℂ)) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (angularVerticalStrip 0 r) ∧
      ∀ α : ℝ, |α| < r → F α = (mollifiedDensity μ (n + 1) (planeConfigRotation i j hij α x) : ℂ) := by
  let Y : Config 2 (n + 1) := fun a => x a + shift
  let path := angularClusterTubePath i i j Y
  have hpath : MapsTo path (angularVerticalStrip 0 r) (orderedPointTube n 0) :=
    mapsTo_angularClusterTubePath_orderedPointTube hij (Or.inl rfl) hγ
      (fun α hα => hmargin α (by simpa only [sub_zero] using hα))
  refine ⟨V ∘ path, hV.comp (differentiable_angularClusterTubePath i i j Y).differentiableOn hpath,
    fun α hα => ?_⟩
  let X := planeConfigRotation i j hij α Y
  have hX : Function.Injective X := by
    intro a b hab
    exact ((hmargin α hα).strictMono hγ).injective (congrFun hab i)
  have hmem : (α : ℂ) ∈ angularVerticalStrip 0 r := by simpa using hα
  have htube := hpath hmem
  change angularClusterTubePath i i j Y (α : ℂ) ∈ orderedPointTube n 0 at htube
  rw [angularClusterTubePath_ofReal i hij Y α] at htube
  have hframe := htrace (angularClusterFrameReal i X) htube
  have hrot : X = fun a => planeConfigRotation i j hij α x a +
      (planeRotation i j α).mulVec shift := by
    funext a
    simp only [X, Y, planeConfigRotation, rotationConfigEquiv_apply, Matrix.mulVec_add]
  calc
    (V ∘ path) α = (separatedMollifiedDensity μ (n + 1) X : ℂ) := by
      simpa only [path, X, Function.comp_apply, angularClusterTubePath_ofReal i hij Y α,
        orderedPhysicalPoint_angularClusterFrameReal] using hframe
    _ = (mollifiedDensity μ (n + 1) X : ℂ) := by rw [separatedMollifiedDensity_of_injective hX]
    _ = _ := by rw [hrot, mollifiedDensity_translate hT]

/-- The actual separated scalar moment extends throughout a vertical angular strip
centered at every strictly time-ordered real tuple. -/
theorem IsProbeTangent.exists_angularMiddleProfile
    {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    {M : MomentDistribution} (hM : RepresentsFieldMoments μ M)
    (hK : HasMeasurableSeparatedDensity M (separatedMollifiedDensity μ))
    (hcut : PointInsertionCutoffEstimate hM hK ht.continuousOn_separatedMollifiedDensity)
    {n : ℕ} {i j : Fin 3} (hij : i ≠ j) (x : Config 2 (n + 1))
    (hx : StrictMono (fun a => x a i)) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (angularVerticalStrip 0 r) ∧
      ∀ α : ℝ, |α| < r → F α = (mollifiedDensity μ (n + 1) (planeConfigRotation i j hij α x) : ℂ) := by
  have hp (p : ℕ) : 0 < N p := Nat.cast_pos.mp (inv_pos.mp (ht.1.1 p))
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hp
  have hm := ht.probeMomentsConverge (hw.uniformProbeMomentBounds ht.1.1)
  obtain ⟨V, hV, htrace⟩ := exists_tangent_holomorphicOrderedMoment ν selectionProbe ht.1 hw hm i
    hM hK ht.continuousOn_separatedMollifiedDensity hcut n
  let w : Point 2 := Pi.single i 1 - x 0
  let Y : Config 2 (n + 1) := fun a => x a + w
  have horder : StrictMono (fun a => Y a i) := by
    intro a b hab
    change x a i + w i < x b i + w i
    linarith only [hx hab]
  have hfirst : 0 < Y 0 i := by
    simp [Y, w]
  obtain ⟨r, γ, hr, hγ, hmargin⟩ := exists_angularClusterMargin_planeConfigRotation hij Y horder hfirst
  obtain ⟨F, hF, hreal⟩ := exists_angularMiddleProfile_of_orderedMoment hij
    (translationInvariantMoments_of_tangent ν selectionProbe ht.1 hw hm) x w hγ
    (fun α hα => hmargin α (abs_le.mp hα.le)) V hV htrace
  exact ⟨r, hr, F, hF, hreal⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
