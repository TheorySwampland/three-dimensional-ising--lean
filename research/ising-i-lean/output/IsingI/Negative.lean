module

public import PositiveFourth.Common
public import QFTModel.Ising3D.QuantumFieldTheory.Definition
import IsingI.Integrate
import NonzeroQFT.RegularitySeparated
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions

/-! Strict negativity for arbitrary nonzero nonnegative smearings. -/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.OsterwalderSchraderAxiom Filter MeasureTheory Set
open scoped Topology

/-- An analytic function on distinct configurations which vanishes in a product
of nonempty open windows vanishes everywhere off the diagonals. Free the
insertions in turn, using connectedness of three-space minus finitely many points. -/
private theorem propagate_zero {n : ℕ} {F : Config 2 n → ℝ}
    (han : ∀ x, Function.Injective x → AnalyticAt ℝ F x)
    (U : Fin n → Set (Point 2)) (hu : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty)
    (hz : ∀ x, Function.Injective x → (∀ i, x i ∈ U i) → F x = 0) :
    ∀ x, Function.Injective x → F x = 0 := by
  have step (S : Finset (Fin n)) : ∀ x : Config 2 n, Function.Injective x →
      (∀ i, i ∉ S → x i ∈ U i) → F x = 0 := by
    induction S using Finset.induction_on with
    | empty =>
      intro x hx h
      exact hz x hx (fun i => h i (by simp))
    | @insert i S hi ih =>
      intro x hx h
      let T := x '' {j | j ≠ i}
      have ht : T.Finite := (finite_range x).subset (image_subset_range _ _)
      have hv : IsOpen Tᶜ := ht.isClosed.isOpen_compl
      have hxv : x i ∈ Tᶜ := by
        rintro ⟨j, hj, he⟩
        exact hj (hx he)
      have hc : IsPreconnected Tᶜ := by
        have hr : 1 < Module.rank ℝ (Point 2) :=
          Module.one_lt_rank_of_one_lt_finrank (by simp [Point])
        exact (ht.countable.isPathConnected_compl_of_one_lt_rank hr).isConnected.isPreconnected
      let Y (y : Point 2) := Function.update x i y
      have hinj (y) (hy : y ∈ Tᶜ) : Function.Injective (Y y) := by
        intro a b hab
        by_cases ha : a = i
        · subst a
          by_contra hb
          have he : y = x b := by simpa [Y, Ne.symm hb] using hab
          exact hy ⟨b, Ne.symm hb, he.symm⟩
        · by_cases hb : b = i
          · subst b
            have he : x a = y := by simpa [Y, ha] using hab
            exact (hy ⟨a, ha, he⟩).elim
          · exact hx (by simpa [Y, ha, hb] using hab)
      have ha : AnalyticOnNhd ℝ (F ∘ Y) Tᶜ := by
        intro y hy
        apply (han (Y y) (hinj y hy)).comp
        refine AnalyticAt.pi (f := fun j z => Y z j) ?_
        intro j
        by_cases hj : j = i
        · subst j
          simp only [Y, Function.update_self]
          exact analyticAt_id
        · simpa only [Y, Function.update_of_ne hj] using
            (analyticAt_const : AnalyticAt ℝ (fun _ : Point 2 => x j) y)
      obtain ⟨y, hy, hyt⟩ := (ht.countable.dense_compl ℝ).inter_open_nonempty _ (hu i) (hne i)
      have he : F ∘ Y =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(hu i).mem_nhds hy, hv.mem_nhds hyt] with z hz' hzt
        apply ih (Y z) (hinj z hzt)
        intro j hj
        by_cases hji : j = i
        · simpa [Y, hji] using hz'
        · simpa [Y, hji] using h j (by simp [hji, hj])
      have := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hyt he hxv
      simpa only [Function.comp_apply, Y, Function.update_eq_self] using this
  exact fun x hx => step Finset.univ x hx (fun i hi => (hi (Finset.mem_univ i)).elim)

variable {ν : CriticalState} {p : NormalizationProbe} {N : ℕ → ℕ} {μ : FieldLaw}

/-- The deficit of the pointwise Wick identity in the canonical representative. -/
private def kernelDeficit (K : CorrelationKernel) (x : Config 2 4) : ℝ :=
  K 2 ![x 0, x 1] * K 2 ![x 2, x 3] +
  K 2 ![x 0, x 2] * K 2 ![x 1, x 3] +
  K 2 ![x 0, x 3] * K 2 ![x 1, x 2] - K 4 x

private theorem injective_pair {x : Config 2 4} (hx : Function.Injective x)
    {i j : Fin 4} (hij : i ≠ j) : Function.Injective ![x i, x j] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [hx.ne hij, (hx.ne hij).symm]

private theorem analytic_kernelDeficit (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (x : Config 2 4) (hx : Function.Injective x) :
    AnalyticAt ℝ (kernelDeficit (mollifiedDensity μ)) x := by
  have hp (i j : Fin 4) (hij : i ≠ j) :
      AnalyticAt ℝ (fun y : Config 2 4 => mollifiedDensity μ 2 ![y i, y j]) x := by
    have ha := (ht.analyticAt_tendsto_mollifiedDensity_of_injective (injective_pair hx hij)).1
    refine ha.comp (f := fun y : Config 2 4 => ![y i, y j]) ?_
    refine AnalyticAt.pi (f := fun k (y : Config 2 4) => ![y i, y j] k) ?_
    intro k
    fin_cases k
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Point 2) i).analyticAt x
    · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Point 2) j).analyticAt x
  exact ((((hp 0 1 (by decide)).mul (hp 2 3 (by decide))).add
    ((hp 0 2 (by decide)).mul (hp 1 3 (by decide)))).add
    ((hp 0 3 (by decide)).mul (hp 1 2 (by decide)))).sub
    (ht.analyticAt_tendsto_mollifiedDensity_of_injective hx).1

/-- Smear each point at a common radius. The convergence of the two- and
four-point functions passes to the fourth deficit. -/
private theorem tendsto_kernelDeficit (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    {x : Config 2 4} (hx : Function.Injective x) :
    Tendsto (fun r : Ioi (0 : ℝ) =>
      fourthDeficit μ (fun i => unitBumpTest (x i) r r.2)) atBot
      (𝓝 (kernelDeficit (mollifiedDensity μ) x)) := by
  have hp (i j : Fin 4) (hij : i ≠ j) :=
    (ht.analyticAt_tendsto_mollifiedDensity_of_injective (injective_pair hx hij)).2
  have h := ((((hp 0 1 (by decide)).mul (hp 2 3 (by decide))).add
    ((hp 0 2 (by decide)).mul (hp 1 3 (by decide)))).add
    ((hp 0 3 (by decide)).mul (hp 1 2 (by decide)))).sub
    (ht.analyticAt_tendsto_mollifiedDensity_of_injective hx).2
  have hpair (a b : Point 2) (r : ℝ) (hr : 0 < r) :
      (fun j => unitBumpTest (![a, b] j) r hr) = ![unitBumpTest a r hr, unitBumpTest b r hr] := by
    funext j
    fin_cases j <;> rfl
  simpa only [mollifiedMoment, ← unitBumpTest_eq_shiftProbe, hpair, fourthDeficit, kernelDeficit] using h

private theorem fourthDeficit_smul_test (μ : FieldLaw) (c : ℝ) (f : Fin 4 → RealTest) :
    fourthDeficit μ (fun i => c • f i) = c ^ 4 * fourthDeficit μ f := by
  have hp (i j : Fin 4) :
      (![c • f i, c • f j] : Fin 2 → RealTest) = fun k => c • ![f i, f j] k := by
    funext k
    fin_cases k <;> rfl
  have hs {n : ℕ} (g : Fin n → RealTest) :
      mixedMoment μ (fun i => c • g i) = c ^ n * mixedMoment μ g := by
    simp only [mixedMoment, map_smul, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const,
      integral_const_mul]
  simp only [fourthDeficit, hp, hs]
  ring

private theorem fourthDeficit_smul_law (μ : FieldLaw) (c : ℝ) (f : Fin 4 → RealTest) :
    fourthDeficit (μ.map (fun ω => c • ω)) f = c ^ 4 * fourthDeficit μ f := by
  simp only [fourthDeficit, mixedMoment_fieldLaw_smul]
  ring

/-- For any point in the four positive windows, sufficiently narrow unit bumps
are bounded by a common multiple of the four tests. The multiple can
depend on the radius. -/
private theorem eventually_bump_envelope {x : Config 2 4} {f : Fin 4 → RealTest}
    (hf : ∀ i y, 0 ≤ f i y) (hx : ∀ i, 0 < f i (x i)) :
    ∀ᶠ r : Ioi (0 : ℝ) in atBot, ∃ C : ℝ, ∀ i y,
      |unitBumpTest (x i) r r.2 y| ≤ (C • f i) y := by
  have hnear : ∀ᶠ r : Ioi (0 : ℝ) in atBot, ∀ i, ∀ y ∈ Metric.closedBall (x i) (r : ℝ),
      f i (x i) / 2 ≤ f i y := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      ((f i).continuous.tendsto (x i) |>.eventually_const_le (half_lt_self (hx i)))
    filter_upwards [tendsto_positiveRadius_atBot.eventually_le_const hδ] with r hr
    exact fun y hy => hsub (Metric.closedBall_subset_closedBall hr hy)
  filter_upwards [hnear] with r hr
  let g (i : Fin 4) := unitBumpTest (x i) r r.2
  obtain ⟨B, hB⟩ := Finite.exists_le (fun i =>
    SchwartzMap.seminorm ℝ 0 0 (g i) / (f i (x i) / 2))
  refine ⟨max B 0, fun i y => ?_⟩
  rw [smul_apply, smul_eq_mul]
  by_cases hy : g i y = 0
  · rw [show unitBumpTest (x i) r r.2 y = 0 from hy, abs_zero]
    exact mul_nonneg (le_max_right _ _) (hf i y)
  have hmem := (isUnitBumpAt_unitBumpTest (x i) r r.2).support hy
  rw [← Real.norm_eq_abs]
  exact (SchwartzMap.norm_le_seminorm ℝ (g i) y).trans
    (((div_le_iff₀ (half_pos (hx i))).mp ((hB i).trans (le_max_left B 0))).trans
      (mul_le_mul_of_nonneg_left (hr i y hmem) (le_max_right _ _)))

/-- A zero deficit at one positive quartet would propagate to every separated
compact quartet, first by the envelope inequality and then by analyticity. -/
private theorem separated_zero_of_zero (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    (hm : ProbeMomentsConverge ν selectionProbe (inverseScale N) μ)
    {f : Fin 4 → RealTest} (hf : ∀ i, f i ≠ 0 ∧ ∀ x, 0 ≤ f i x)
    (hz : fourthDeficit μ f = 0) (g : Fin 4 → RealTest)
    (hc : ∀ i, HasCompactSupport (g i : Point 2 → ℝ))
    (hd : Pairwise (fun i j => Disjoint (tsupport (g i : Point 2 → ℝ))
      (tsupport (g j : Point 2 → ℝ)))) :
    fourthDeficit μ g = 0 := by
  obtain ⟨M, hM, hOrd⟩ := ht.exists_orderedMollifiedDensity (fun n =>
    (ht.continuousOn_mollifiedDensity_of_injective n).mono
      (fun _ hx => DistinctAxisProjections.injective hx))
  have hK : HasSeparatedMomentDensity M (mollifiedDensity μ) :=
    hOrd.of_continuousRepresentative fun n _ _ =>
      ⟨ht.continuousOn_mollifiedDensity_of_injective n,
        ae_restrict_of_ae (orderedMollifiedDensity_ae_eq μ n).symm⟩
  let U (i : Fin 4) := {x | 0 < f i x}
  have hu (i) : IsOpen (U i) := isOpen_lt continuous_const (f i).continuous
  have hne (i) : (U i).Nonempty := by
    by_contra h
    apply (hf i).1
    ext x
    exact le_antisymm (le_of_not_gt fun hpos => h ⟨x, hpos⟩) ((hf i).2 x)
  refine fourthDeficit_zero_of_kernel hM hK
    (propagate_zero (analytic_kernelDeficit ht) U hu hne ?_) g hc hd
  intro x hx hxU
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_kernelDeficit ht hx)
    tendsto_const_nhds ?_
  filter_upwards [eventually_bump_envelope (x := x) (f := f) (fun i => (hf i).2) hxU] with r hr
  obtain ⟨C, hC⟩ := hr
  have hle := hm.abs_fourthDeficit_le ht.1.1 (f := fun i => C • f i)
    (g := fun i => unitBumpTest (x i) r r.2) hC
  rw [fourthDeficit_smul_test, hz, mul_zero] at hle
  exact abs_nonpos_iff.mp hle

/-- Transfer to the selection probe where the canonical densities are known to
be analytic. The strictly negative diagonal cumulant ensures positive variance,
and multiplication by the change of units preserves the separated witness. -/
theorem fourthDeficit_pos (h : PositiveFourthLimit ν p N μ) (f : Fin 4 → RealTest)
    (hf : ∀ i, f i ≠ 0 ∧ ∀ x, 0 ≤ f i x) : 0 < fourthDeficit μ f := by
  have hnn : 0 ≤ fourthDeficit μ f :=
    (abs_nonneg _).trans (h.moments.abs_fourthDeficit_le h.tangent.1.1 (g := f)
      (fun i x => (abs_of_nonneg ((hf i).2 x)).le))
  refine lt_of_le_of_ne hnn fun hz => ?_
  have hv : 0 < ∫ ω : TemperedField, (ω selectionProbe.test)^2 ∂μ.toMeasure := by
    refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun he => ?_
    have hd := sub_neg.mp (h.strictFourth selectionProbe.test selectionProbe.nonnegative
      selectionProbe.nonzero)
    rw [← he, zero_pow (by decide : 2 ≠ 0), mul_zero] at hd
    exact hd.not_ge (integral_nonneg fun _ => by positivity)
  let c := (Real.sqrt (∫ ω : TemperedField, (ω selectionProbe.test)^2 ∂μ.toMeasure))⁻¹
  have hcp : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hv)
  have ht := h.tangent.changeProbe_of_pos h.moments selectionProbe hv
  have hm := h.moments.changeProbe_of_pos h.tangent.1.1 selectionProbe hv
  obtain ⟨g, _, hc, hd, hg⟩ := h.separated
  have hzero : fourthDeficit (μ.map (fun ω => c • ω)) f = 0 := by
    rw [fourthDeficit_smul_law, ← hz, mul_zero]
  have hbad := separated_zero_of_zero ht hm hf hzero g hc hd
  rw [fourthDeficit_smul_law, fourthDeficit_eq_neg_connected μ h.qft.2.1] at hbad
  exact (mul_pos (pow_pos hcp 4) (neg_pos.mpr hg)).ne' hbad

/-- The four tests may be unrelated. Their supports can overlap, coincide,
or lie in four disjoint regions. -/
theorem negative_of_positive_fourth (h : PositiveFourthLimit ν p N μ) :
    QFTModel.Ising3D.QuantumFieldTheory.HasNegativeFourthCumulants μ := by
  intro f hf
  have hn := neg_neg_of_pos (fourthDeficit_pos h f hf)
  simpa only [QFTModel.Ising3D.centeredFourthCumulant, QFTModel.Ising3D.wickSum,
    fourthDeficit, mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    neg_sub] using hn

end IsingI
end
