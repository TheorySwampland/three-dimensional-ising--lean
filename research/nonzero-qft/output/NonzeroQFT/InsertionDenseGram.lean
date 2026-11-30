module

public import NonzeroQFT.InsertionPoint
import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform strong approximation of separated positive-side point words. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open Filter Metric OsterwalderSchraderAxiom Set
open scoped Topology InnerProductSpace

variable {μ : FieldLaw} {m : FieldMirror} {M : MomentDistribution} {K : CorrelationKernel}
variable {D : Datum μ m} {k : ℕ}

/-- A point vector approximated by all sufficiently narrow positive-side unit bumps. -/
def IsPointWord (D : Datum μ m) (x : Config 2 k) (v : Hilbert D) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ f : Fin k → Probe m,
    (∀ i, IsUnitBumpAt (f i).val (x i) δ) →
    dist (word D (wordOfProbes f) : Hilbert D) v < ε

/-- The approximation holds for a common upper bound on the individual bump radii. -/
theorem IsPointWord.tendsto {x : Config 2 k} {v : Hilbert D} (hv : IsPointWord D x v)
    {ι : Type*} {F : Filter ι} (f : ι → Fin k → Probe m) (r : ι → Fin k → ℝ)
    (hr : ∀ i, Tendsto (fun a => r a i) F (𝓝 0))
    (hf : ∀ᶠ a in F, ∀ i, IsUnitBumpAt (f a i).val (x i) (r a i)) :
    Tendsto (fun a => (word D (wordOfProbes (f a)) : Hilbert D)) F (𝓝 v) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hδb⟩ := hv ε hε
  have hr' : ∀ᶠ a in F, ∀ i, r a i ≤ δ :=
    eventually_all.mpr fun i => (hr i).eventually_le_const hδ
  filter_upwards [hf, hr'] with a hfa hra
  exact hδb (f a) fun i => (hfa i).mono (hra i)

/-- Pointwise convergence for every shrinking family implies a profile-independent
radius for each requested approximation error. -/
theorem isPointWord_of_tendsto {x : Config 2 k} {v : Hilbert D}
    (hv : ∀ f : ℕ → Fin k → Probe m, ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) →
      (∀ n i, IsUnitBumpAt (f n i).val (x i) (r n)) →
      Tendsto (fun n => (word D (wordOfProbes (f n)) : Hilbert D)) atTop (𝓝 v)) :
    IsPointWord D x v := by
  intro ε hε
  by_contra! h
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  choose f hf hfar using fun n => h (r n) (hr n)
  have hlim := hv f r tendsto_one_div_add_atTop_nhds_zero_nat hf
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hlim ε hε).exists
  exact (not_lt_of_ge (hfar n)) hn

/-- At separated positive centers the point vector comes from the reflected
separated density and is approximated by all positive-side unit bumps. -/
theorem exists_isPointWord_of_separatedDensity
    (D : Datum μ m) (hM : RepresentsFieldMoments μ M) (hK : HasMeasurableSeparatedDensity M K)
    {x : Config 2 k} (hx : ∀ i, 0 < m.level (x i))
    (hsep : Function.Injective (Fin.append (fun i => m.reflect.symm (x i)) x))
    (hcont : ContinuousAt (K (k + k)) (Fin.append (fun i => m.reflect.symm (x i)) x)) :
    ∃ v : Hilbert D, IsPointWord D x v ∧
      ⟪v, v⟫_ℂ = (K (k + k) (Fin.append (fun i => m.reflect.symm (x i)) x) : ℂ) := by
  obtain ⟨v, hvv, hv⟩ := exists_pointWord D hM hK hx hsep hcont
  exact ⟨v, isPointWord_of_tendsto
    (fun f r hr hf => hv f (fun n _ => r n) (fun _ => hr) (Eventually.of_forall hf)), hvv⟩

/-- A concrete shrinking family of positive-side unit bump probes exists at
every strictly positive tuple. -/
theorem exists_unitBumpProbes_tendsto {x : Config 2 k} (hx : ∀ i, 0 < m.level (x i)) :
    ∃ (f : ℕ → Fin k → Probe m) (r : ℕ → ℝ), Tendsto r atTop (𝓝 0) ∧
      (∀ n, 0 < r n) ∧ ∀ n i, IsUnitBumpAt (f n i).val (x i) (r n) := by
  obtain ⟨R, hR, hpositive⟩ := m.exists_positive_center_radius x hx
  let r (n : ℕ) : ℝ := R * (1 / 2 : ℝ) ^ n
  have hr (n : ℕ) : 0 < r n := mul_pos hR (pow_pos (by norm_num) n)
  have hrR (n : ℕ) : r n ≤ R :=
    mul_le_of_le_one_right hR.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hr₀ : Tendsto r atTop (𝓝 0) := by
    simpa only [r, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul R
  let f (n : ℕ) (i : Fin k) : Probe m :=
    Probe.ofUnitBumpAt (isUnitBumpAt_unitBumpTest (x i) (r n) (hr n))
      (fun y hy => hpositive i y (Metric.closedBall_subset_closedBall (hrR n) hy))
  exact ⟨f, r, hr₀, hr, fun n i => isUnitBumpAt_unitBumpTest (x i) (r n) (hr n)⟩

/-- Uniqueness of the strongly approximated point vector at positive centers. -/
theorem IsPointWord.eq {x : Config 2 k} {v w : Hilbert D} (hv : IsPointWord D x v)
    (hw : IsPointWord D x w) (hx : ∀ i, 0 < m.level (x i)) : v = w := by
  obtain ⟨f, r, hr, _, hfr⟩ := exists_unitBumpProbes_tendsto hx
  exact tendsto_nhds_unique
    (hv.tendsto f (fun n _ => r n) (fun _ => hr) (Eventually.of_forall hfr))
    (hw.tendsto f (fun n _ => r n) (fun _ => hr) (Eventually.of_forall hfr))

/-- The Gram entry between two point words is the separated density at their
reflected and unreflected centers. -/
theorem inner_of_isPointWord (hM : RepresentsFieldMoments μ M)
    (hK : HasMeasurableSeparatedDensity M K) {l : ℕ} {x : Config 2 k} {y : Config 2 l}
    {v w : Hilbert D} (hv : IsPointWord D x v) (hw : IsPointWord D y w)
    (hx : ∀ i, 0 < m.level (x i)) (hy : ∀ j, 0 < m.level (y j))
    (hsep : Function.Injective (Fin.append (fun i => m.reflect.symm (x i)) y))
    (hcont : ContinuousAt (K (k + l)) (Fin.append (fun i => m.reflect.symm (x i)) y)) :
    ⟪v, w⟫_ℂ = (K (k + l) (Fin.append (fun i => m.reflect.symm (x i)) y) : ℂ) := by
  obtain ⟨f, r, hr, _, hfr⟩ := exists_unitBumpProbes_tendsto hx
  obtain ⟨g, s, hs, _, hgs⟩ := exists_unitBumpProbes_tendsto hy
  have hfv := hv.tendsto f (fun n _ => r n) (fun _ => hr) (Eventually.of_forall hfr)
  have hgw := hw.tendsto g (fun n _ => s n) (fun _ => hs) (Eventually.of_forall hgs)
  exact tendsto_nhds_unique ((hfv.comp tendsto_fst).inner (hgw.comp tendsto_snd))
    (tendsto_inner_wordOfProbes_of_unitBumpAt D hM hK hsep hcont f g
      (fun n _ => r n) (fun n _ => s n) (fun _ => hr) (fun _ => hs)
      (Eventually.of_forall hfr) (Eventually.of_forall hgs))

private theorem recenter_unitBump {f : RealTest} {x y : Point 2} {r R : ℝ}
    (hf : IsUnitBumpAt f x r) (hxy : dist x y + r ≤ R) : IsUnitBumpAt f y R := by
  refine ⟨hf.nonneg, hf.mass, fun z hz => Metric.mem_closedBall.mpr ?_⟩
  calc
    dist z y ≤ dist z x + dist x y := dist_triangle _ _ _
    _ ≤ R := by linarith [Metric.mem_closedBall.mp (hf.support hz)]

private theorem recenter_probe_tuple {x y : Config 2 k} {r δ : ℝ} {f : Fin k → Probe m}
    (hxy : dist y x < δ / 2) (hr : r ≤ δ / 2)
    (hf : ∀ i, IsUnitBumpAt (f i).val (y i) r) :
    ∀ i, IsUnitBumpAt (f i).val (x i) δ := by
  intro i
  exact recenter_unitBump (hf i) (by linarith [dist_le_pi_dist y x i])

/-- A single local radius at a point center controls nearby bump words and point
vectors. -/
theorem IsPointWord.exists_radius_dist_le {x : Config 2 k} {v : Hilbert D}
    (hv : IsPointWord D x v) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {y : Config 2 k}, dist y x < δ →
      (∀ (f : Fin k → Probe m), (∀ i, IsUnitBumpAt (f i).val (y i) δ) →
        dist (word D (wordOfProbes f) : Hilbert D) v < ε) ∧
      (∀ {w : Hilbert D}, (∀ i, 0 < m.level (y i)) → IsPointWord D y w → dist w v ≤ ε) := by
  obtain ⟨R, hR, hRb⟩ := hv ε hε
  refine ⟨R / 2, half_pos hR, fun {y} hy => ⟨fun f hf => ?_, fun {w} hypos hw => ?_⟩⟩
  · exact hRb f (recenter_probe_tuple hy le_rfl hf)
  · obtain ⟨f, r, hr, _, hfr⟩ := exists_unitBumpProbes_tendsto hypos
    have hlim := hw.tendsto f (fun n _ => r n) (fun _ => hr) (Eventually.of_forall hfr)
    apply le_of_tendsto (hlim.dist tendsto_const_nhds)
    filter_upwards [hr.eventually_le_const (half_pos hR)] with n hn
    exact (hRb (f n) (recenter_probe_tuple hy hn (hfr n))).le

/-- A positive-side point-word family is continuous in the centers. -/
theorem continuousOn_of_isPointWord {s : Set (Config 2 k)} {V : Config 2 k → Hilbert D}
    (hpos : ∀ x ∈ s, ∀ i, 0 < m.level (x i))
    (hV : ∀ x ∈ s, IsPointWord D x (V x)) : ContinuousOn V s := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  obtain ⟨δ, hδ, h⟩ := (hV x hx).exists_radius_dist_le (half_pos hε)
  exact ⟨δ, hδ, fun y hy hxy => ((h hxy).2 (hpos y hy) (hV y hy)).trans_lt (half_lt_self hε)⟩

/-- All positive-side unit bump words approximate their point vectors uniformly
on a compact set of strictly positive centers. The individual support radii may
vary independently under the single upper bound. -/
theorem exists_radius_dist_lt_of_isCompact_of_isPointWord
    {s : Set (Config 2 k)} (hs : IsCompact s) {V : Config 2 k → Hilbert D}
    (hpos : ∀ x ∈ s, ∀ i, 0 < m.level (x i))
    (hV : ∀ x ∈ s, IsPointWord D x (V x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ x ∈ s, ∀ (f : Fin k → Probe m) (r : Fin k → ℝ),
      (∀ i, r i ≤ δ) → (∀ i, IsUnitBumpAt (f i).val (x i) (r i)) →
      dist (word D (wordOfProbes f) : Hilbert D) (V x) < ε := by
  classical
  choose R hR h using fun x : s => (hV x x.property).exists_radius_dist_le (half_pos hε)
  have hcover : s ⊆ ⋃ x : s, Metric.ball x.val (R x) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hR ⟨x, hx⟩)⟩
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover (fun x : s => Metric.ball x.val (R x))
    (fun _ => Metric.isOpen_ball) hcover
  obtain ⟨δ, hδ, hδt⟩ : ∃ δ > (0 : ℝ), ∀ x ∈ t, δ ≤ R x := by
    have hnear : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x : t, δ ≤ R x.val := by
      apply eventually_all.mpr
      intro x
      have hx : ∀ᶠ δ : ℝ in 𝓝 0, δ ≤ R x.val :=
        (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).eventually_le_const (hR x.val)
      exact hx.filter_mono nhdsWithin_le_nhds
    have hne : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ x ∈ t, δ ≤ R x := by
      exact hnear.mono fun _ hδ x hx => hδ ⟨x, hx⟩
    have hposδ : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    exact (hposδ.and hne).exists
  refine ⟨δ, hδ, fun x hx f r hr hf => ?_⟩
  obtain ⟨y, hy⟩ := mem_iUnion.mp (ht hx)
  obtain ⟨hyt, hyx⟩ := mem_iUnion.mp hy
  have hnear := h y (Metric.mem_ball.mp hyx)
  have hb := hnear.1 f (fun i => (hf i).mono ((hr i).trans (hδt y hyt)))
  have hp := hnear.2 (hpos x hx) (hV x hx)
  calc
    _ ≤ dist (word D (wordOfProbes f) : Hilbert D) (V y) + dist (V y) (V x) :=
      dist_triangle _ _ _
    _ < ε := by rw [dist_comm (V y)]; linarith

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
