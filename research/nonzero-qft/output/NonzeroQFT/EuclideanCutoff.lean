module

public import NonzeroQFT.OSWeightedLimit

/-! Exact lattice symmetries of cutoff functionals, and stability under small changes of test. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom MeasureTheory Filter
open scoped Topology

/-- Relabelling every site by a symmetry of the spin correlations preserves a joint
moment whenever the relabelled lattice evaluations agree. -/
theorem cutoffJointMoment_reindex (ν : ProbabilityMeasure SpinConfiguration)
    (p : NormalizationProbe) {a : ℝ} (ha : 0 < a) {n : ℕ} (e : Site ≃ Site)
    (hspin : ∀ z : Fin n → Site, (∫ σ, ∏ i, spinValue σ (e (z i)) ∂ν.toMeasure) =
      ∫ σ, ∏ i, spinValue σ (z i) ∂ν.toMeasure)
    (f g : Test 2 n) (hfg : ∀ z : Fin n → Site,
      g (fun i => latticePoint a (z i)) = f (fun i => latticePoint a (e (z i)))) :
    cutoffJointMoment ν p a n g = cutoffJointMoment ν p a n f := by
  let E := Equiv.piCongrRight (fun _ : Fin n => e)
  let t (h : Test 2 n) (z : Fin n → Site) :=
    (cutoffSpinCorrelation ν p a z : ℂ) * h (fun i => latticePoint a (z i))
  have hsum (h : Test 2 n) : ∑' z, t h z = cutoffJointMoment ν p a n h :=
    (hasSum_cutoffSpinCorrelation ν p a h (summable_norm_joint_latticePoint ha n h)).tsum_eq
  rw [← hsum g, ← hsum f, ← E.tsum_eq (t f)]
  apply tsum_congr
  intro z
  simp only [t, E, Equiv.piCongrRight_apply, Pi.map_apply, cutoffSpinCorrelation, hspin, hfg]

/-- Round a translation to a lattice vector at each mesh. -/
def translationSite (a : ℝ) (v : Point 2) : Site := fun i => ⌊v i / a⌋

/-- The coordinatewise rounding error is bounded by the mesh in the sup norm. -/
theorem norm_latticePoint_translationSite_sub_le {a : ℝ} (ha : 0 < a) (v : Point 2) :
    ‖latticePoint a (translationSite a v) - v‖ ≤ a := by
  apply (pi_norm_le_iff_of_nonneg ha.le).mpr
  intro i
  change |a * (⌊v i / a⌋ : ℤ) - v i| ≤ a
  rw [abs_sub_comm, mul_comm, abs_of_nonneg (Int.sub_floor_div_mul_nonneg _ ha)]
  exact (Int.sub_floor_div_mul_lt _ ha).le

/-- Physical lattice translations approximate every fixed real translation on any
vanishing positive mesh sequence. -/
theorem tendsto_latticePoint_translationSite {a : ℕ → ℝ} (ha : IsMesh a) (v : Point 2) :
    Tendsto (fun j => latticePoint (a j) (translationSite (a j) v)) atTop (𝓝 v) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun j => norm_nonneg _) (fun j => norm_latticePoint_translationSite_sub_le
    (ha.1 j) v) ha.2

/-- The weighted estimate controls every test with one continuous bound at fixed arity. -/
theorem WeightedCorrelationGrowth.exists_continuous_cutoff_bound
    {ν : ProbabilityMeasure SpinConfiguration} {p : NormalizationProbe} {a : ℕ → ℝ}
    (hw : WeightedCorrelationGrowth ν p a) (ha : ∀ j, 0 < a j) {n : ℕ} (hn : 0 < n) :
    ∃ b : Test 2 n → ℝ, Continuous b ∧ b 0 = 0 ∧
      ∀ᶠ j in atTop, ∀ f, ‖cutoffJointMoment ν p (a j) n f‖ ≤ b f := by
  obtain ⟨s, D, _, hD, hbound⟩ := hw
  let k := n * s
  let B := D ^ n * Real.sqrt (n.factorial : ℝ)
  let C := Real.sqrt (1 + (n : ℝ) * (2 + 1)) ^ k
  let q : Seminorm ℂ (Test 2 n) :=
    (Finset.Iic (k, k)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2)
  let b (f : Test 2 n) : ℝ := B * (C * (2 ^ k * q f))
  have hq : Continuous q :=
    (schwartz_withSeminorms ℂ (Config 2 n) ℂ).continuous_finsetSup_seminorm _
  refine ⟨b, ((hq.const_mul _).const_mul _).const_mul _, by simp [b], ?_⟩
  filter_upwards [hbound n hn] with j hj f
  exact (norm_cutoffJointMoment_le_weighted ν p (a j) s f
    (summable_norm_joint_latticePoint (ha j) n f) B hj).trans
      (mul_le_mul_of_nonneg_left (growthSeminorm_le_schwartzSeminorm k f) (by positivity))

/-- The weighted total variation estimate also controls a varying test tending to zero in
Schwartz space. This is needed when a fixed translation is rounded differently at each mesh. -/
theorem WeightedCorrelationGrowth.tendsto_zero_of_test {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} (hw : WeightedCorrelationGrowth ν p a)
    (ha : ∀ j, 0 < a j) {n : ℕ} (hn : 0 < n)
    {f : ℕ → Test 2 n} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun j => cutoffJointMoment ν p (a j) n (f j)) atTop (𝓝 0) := by
  obtain ⟨b, hb, hb0, hbound⟩ := hw.exists_continuous_cutoff_bound ha hn
  apply squeeze_zero_norm' (hbound.mono fun j hj => hj (f j))
  simpa only [Function.comp_def, hb0] using (hb.tendsto 0).comp hf

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
