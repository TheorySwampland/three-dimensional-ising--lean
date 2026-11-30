module

public import NonzeroQFT.OSCutoff
import NonzeroQFT.OSJointSampling
public import NonzeroQFT.OSTensor
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Reflection positivity for lattice cutoffs and their joint distribution limits. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory NonzeroQFT OsterwalderSchraderAxiom
open scoped ContDiff Topology

/-- The OS-I reflection positivity axiom E2 for a Schwinger family. -/
def OSReflectionPositive {d : ℕ} (S : SchwingerFamily d) : Prop :=
  ∀ (F : Borchers d), (∀ n, IsPositiveTimeTest (F.funcs n)) →
    ∃ H : (n m : ℕ) → ZeroTest d (n + m),
      (∀ n m, OSTensorRelation (F.funcs n) (F.funcs m) (H n m).val) ∧
      let form := osInnerProduct S F F H
      form.im = 0 ∧ 0 ≤ form.re

/-- For fixed joint tests, the reality and nonnegativity of an OS quadratic sum
are preserved under pointwise convergence of the Schwinger family. -/
theorem osInnerProduct_nonnegative_of_tendsto {d : ℕ} {ι : Type*} {l : Filter ι} [l.NeBot]
    {S : ι → SchwingerFamily d} {T : SchwingerFamily d}
    (F : Borchers d) (H : (n m : ℕ) → ZeroTest d (n + m))
    (hconv : ∀ n f, Tendsto (fun i => S i n f) l (𝓝 (T n f)))
    (hpos : ∀ᶠ i in l,
      (osInnerProduct (S i) F F H).im = 0 ∧ 0 ≤ (osInnerProduct (S i) F F H).re) :
    (osInnerProduct T F F H).im = 0 ∧ 0 ≤ (osInnerProduct T F F H).re := by
  have hlimit :
      Tendsto (fun i => osInnerProduct (S i) F F H) l (𝓝 (osInnerProduct T F F H)) := by
    unfold osInnerProduct
    exact tendsto_finsetSum _ fun n _ =>
      tendsto_finsetSum _ fun m _ => hconv (n + m) (H n m)
  constructor
  · exact isClosed_singleton.mem_of_tendsto
      (Complex.continuous_im.continuousAt.tendsto.comp hlimit) (hpos.mono fun _ h => h.1)
  · exact ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hlimit)
      (hpos.mono fun _ h => h.2)

/-- Reflection positivity passes to a pointwise limit on the joint OS test spaces.
An approximating family supplies the reflected tensors, whose values on configurations
determine them uniquely. -/
theorem osReflectionPositive_of_tendsto {d : ℕ} {ι : Type*} {l : Filter ι} [l.NeBot]
    {S : ι → SchwingerFamily d} {T : SchwingerFamily d}
    (hconv : ∀ n f, Tendsto (fun i => S i n f) l (𝓝 (T n f)))
    (hpos : ∀ᶠ i in l, OSReflectionPositive (S i)) :
    OSReflectionPositive T := by
  intro F hF
  obtain ⟨i, hi⟩ := hpos.exists
  obtain ⟨H, hH, _⟩ := hi F hF
  have hform : ∀ᶠ i in l,
      (osInnerProduct (S i) F F H).im = 0 ∧ 0 ≤ (osInnerProduct (S i) F F H).re := by
    filter_upwards [hpos] with i hi
    obtain ⟨G, hG, hform⟩ := hi F hF
    have heq : G = H := by
      funext n m
      apply Subtype.ext
      exact SchwartzMap.ext fun x => (hG n m x).trans (hH n m x).symm
    simpa only [heq] using hform
  exact ⟨H, hH, osInnerProduct_nonnegative_of_tendsto F H hconv hform⟩

private theorem eq_of_mem_orderedPositiveTimeRegion_of_time_eq
    {d n : ℕ} {x : Config d n} (hx : x ∈ orderedPositiveTimeRegion d n)
    {i j : Fin n} (hij : x i 0 = x j 0) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (hx i).2 j hlt |>.ne hij
  · exact (hx j).2 i hlt |>.ne hij.symm

private theorem split_reflection_outside_of_coincidence
    {d n m : ℕ} {x : Config d (n + m)} (hx : x ∈ coincidenceLocus d (n + m)) :
    configReflection d n (configSplit d n m x).1 ∉ orderedPositiveTimeRegion d n ∨
      (configSplit d n m x).2 ∉ orderedPositiveTimeRegion d m := by
  by_contra! h
  rcases hx with ⟨i, j, hij, hsame⟩
  have hn (a : Fin n) : 0 < -(x (Fin.castAdd m a) 0) := by
    simpa [timeReflectionN, timeReflection] using (h.1 a).1
  have hp (b : Fin m) : 0 < x (Fin.natAdd n b) 0 := by
    simpa using (h.2 b).1
  rcases finSumFinEquiv.surjective i with ⟨i', rfl⟩
  rcases finSumFinEquiv.surjective j with ⟨j', rfl⟩
  rcases i' with a | b <;> rcases j' with a' | b' <;>
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] at hij hsame
  · apply hij
    congr 1
    apply eq_of_mem_orderedPositiveTimeRegion_of_time_eq h.1
    simp [timeReflectionN, timeReflection, hsame]
  · have heq := congrFun hsame (0 : Fin (d + 1))
    linarith [hn a, hp b']
  · have heq := congrFun hsame (0 : Fin (d + 1))
    linarith [hp b, hn a']
  · exact hij <| congrArg (Fin.natAdd n) <|
      eq_of_mem_orderedPositiveTimeRegion_of_time_eq h.2 (by simp [hsame])

/-- An ordered positive-time tensor is flat on coincidence diagonals after reflecting
its first block. -/
theorem vanishesOnDiagonal_of_osTensorRelation
    {d n m : ℕ} {f : Test d n} {g : Test d m} {h : Test d (n + m)}
    (hf : IsPositiveTimeTest f) (hg : IsPositiveTimeTest g)
    (htensor : OSTensorRelation f g h) : VanishesOnDiagonal h := by
  intro k x hx
  let L : Config d (n + m) →L[ℝ] Config d n :=
    (configReflection d n).toContinuousLinearMap.comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (configSplit d n m).toContinuousLinearMap)
  let R : Config d (n + m) →L[ℝ] Config d m :=
    (ContinuousLinearMap.snd ℝ _ _).comp (configSplit d n m).toContinuousLinearMap
  let c : ℂ →L[ℝ] ℂ := Complex.conjCLE
  have htensor' : (h : Config d (n + m) → ℂ) =
      fun y => (c ∘ f ∘ L) y * (g ∘ R) y := by
    funext y
    have hfirst : timeReflectionN d (configSplit d n m y).1 =
        (fun i => timeReflection d (y (Fin.castAdd m i))) := by
      funext i
      simp [timeReflectionN]
    have hsecond : (configSplit d n m y).2 = (fun j => y (Fin.natAdd n j)) := by
      funext j
      simp
    simpa [c, L, R, Function.comp_def, hfirst, hsecond] using htensor y
  rw [htensor']
  apply iteratedFDeriv_mul_eq_zero_of_flat
    (c.contDiff.comp ((f.smooth _).comp L.contDiff))
    ((g.smooth _).comp R.contDiff)
  rcases split_reflection_outside_of_coincidence hx with hL | hR
  · left
    intro j
    erw [c.iteratedFDeriv_comp_left ((f.smooth _).comp L.contDiff).contDiffAt
      (by exact_mod_cast le_top)]
    rw [iteratedFDeriv_comp_clm_eq_zero_of_flat (f.smooth _) L (hf j (L x) hL)]
    ext v
    simp
  · right
    intro j
    exact iteratedFDeriv_comp_clm_eq_zero_of_flat (g.smooth _) R (hg j (R x) hR)

/-- Positive-time Schwartz tests admit a reflected tensor in the joint OS test space. -/
theorem exists_osTensorRelation
    {d n m : ℕ} {f : Test d n} {g : Test d m}
    (hf : IsPositiveTimeTest f) (hg : IsPositiveTimeTest g) :
    ∃ h : ZeroTest d (n + m), OSTensorRelation f g h.val := by
  let f' : Test d n := SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (configReflection d n) f)
  let h := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (configSplit d n m)
    (SchwartzMap.externalProduct f' g)
  have hrel : OSTensorRelation f g h := by
    intro x
    change SchwartzMap.externalProduct f' g (configSplit d n m x) = _
    rw [SchwartzMap.externalProduct_apply]
    have hfirst : timeReflectionN d (configSplit d n m x).1 =
        (fun i => timeReflection d (x (Fin.castAdd m i))) := by rfl
    have hsecond : (configSplit d n m x).2 = (fun j => x (Fin.natAdd n j)) := by rfl
    simp [f', hfirst, hsecond]
  exact ⟨⟨h, vanishesOnDiagonal_of_osTensorRelation hf hg hrel⟩, hrel⟩

/-- Reflection of lattice sites across the time-zero coordinate plane. -/
def latticeTimeReflection : Site ≃ Site where
  toFun z i := if i = 0 then -z i else z i
  invFun z i := if i = 0 then -z i else z i
  left_inv z := by
    ext i
    by_cases hi : i = 0 <;> simp [hi]
  right_inv z := by
    ext i
    by_cases hi : i = 0 <;> simp [hi]

private theorem latticePoint_reflect (a : ℝ) (z : Site) :
    latticePoint a (latticeTimeReflection z) = timeReflection 2 (latticePoint a z) := by
  funext i
  by_cases hi : i = 0
  · subst i
    simp [latticePoint, latticeTimeReflection, timeReflection]
  · simp [latticePoint, latticeTimeReflection, timeReflection, hi]

/-- Reflection positivity for continuous spin observables of the positive-time sites. -/
def LatticeSpinReflectionPositive (ν : ProbabilityMeasure SpinConfiguration) : Prop :=
  ∀ A : SpinConfiguration → ℂ, Continuous A →
    (∀ σ τ, (∀ z : Site, 0 < z 0 → σ z = τ z) → A σ = A τ) →
    let q := ∫ σ, starRingEnd ℂ (A (σ ∘ latticeTimeReflection)) * A σ ∂ν.toMeasure
    q.im = 0 ∧ 0 ≤ q.re

private def latticeSampleTerm (c a : ℝ) (σ : SpinConfiguration)
    {n : ℕ} (f : Test 2 n) (z : Fin n → Site) : ℂ :=
  ((∏ i, c * (a ^ 3 * spinValue σ (z i)) : ℝ) : ℂ) * f (fun i => latticePoint a (z i))

private def latticeSample (c a : ℝ) (σ : SpinConfiguration) {n : ℕ} (f : Test 2 n) : ℂ :=
  ∑' z, latticeSampleTerm c a σ f z

private theorem norm_latticeSampleTerm (c a : ℝ) (σ : SpinConfiguration)
    {n : ℕ} (f : Test 2 n) (z : Fin n → Site) :
    ‖latticeSampleTerm c a σ f z‖ = ‖c * a ^ 3‖ ^ n * ‖f (fun i => latticePoint a (z i))‖ := by
  have hspin (i : Fin n) : ‖spinValue σ (z i)‖ = 1 := by
    unfold spinValue
    split <;> simp
  simp [latticeSampleTerm, norm_mul, norm_prod, hspin, mul_pow]

private theorem summable_norm_latticeSampleTerm {a : ℝ} (ha : 0 < a)
    (c : ℝ) (σ : SpinConfiguration) {n : ℕ} (f : Test 2 n) :
    Summable (fun z => ‖latticeSampleTerm c a σ f z‖) := by
  simp_rw [norm_latticeSampleTerm]
  exact (summable_norm_joint_latticePoint ha n f).mul_left _

private theorem latticeSample_bounded {c a : ℝ} (ha : 0 < a)
    {n : ℕ} (f : Test 2 n) : ∃ C : ℝ, ∀ σ, ‖latticeSample c a σ f‖ ≤ C := by
  refine ⟨∑' z : Fin n → Site, ‖c * a ^ 3‖ ^ n *
    ‖f (fun i => latticePoint a (z i))‖, fun σ => ?_⟩
  simpa only [latticeSample, ← norm_latticeSampleTerm c a σ f] using
    norm_tsum_le_tsum_norm (summable_norm_latticeSampleTerm ha c σ f)

private theorem latticeSample_continuous {a : ℝ} (ha : 0 < a) (c : ℝ)
    {n : ℕ} (f : Test 2 n) : Continuous (fun σ => latticeSample c a σ f) := by
  unfold latticeSample
  refine continuous_tsum (u := fun z : Fin n → Site =>
    ‖c * a ^ 3‖ ^ n * ‖f (fun i => latticePoint a (z i))‖) ?_
    ((summable_norm_joint_latticePoint ha n f).mul_left _) ?_
  · intro z
    unfold latticeSampleTerm
    apply Continuous.mul_const
    apply Complex.continuous_ofReal.comp
    refine continuous_finsetProd _ fun i _ => ?_
    apply Continuous.const_mul
    apply Continuous.const_mul
    exact (continuous_of_discreteTopology
      (f := fun b : Bool => if b then (1 : ℝ) else -1)).comp (continuous_apply (z i))
  · exact fun z σ => (norm_latticeSampleTerm c a σ f z).le

private theorem latticeSample_depends {c a : ℝ} (ha : 0 < a)
    {n : ℕ} {f : Test 2 n} (hf : IsPositiveTimeTest f)
    {σ τ : SpinConfiguration} (hστ : ∀ z : Site, 0 < z 0 → σ z = τ z) :
    latticeSample c a σ f = latticeSample c a τ f := by
  apply tsum_congr
  intro z
  by_cases hpos : ∀ i : Fin n, 0 < z i 0
  · simp only [latticeSampleTerm, spinValue, hστ _ (hpos _)]
  · have hout : (fun i => latticePoint a (z i)) ∉ orderedPositiveTimeRegion 2 n := by
      intro hin
      apply hpos
      intro i
      exact_mod_cast (pos_of_mul_pos_right (hin i).1 ha.le : 0 < (z i 0 : ℝ))
    have hz := congrArg (fun D => D 0) (hf 0 _ hout)
    have hfz : f (fun i => latticePoint a (z i)) = 0 := by
      simpa only [iteratedFDeriv_zero_apply, zero_apply] using hz
    simp [latticeSampleTerm, hfz]

private theorem latticeSample_integrable {c a : ℝ} (ha : 0 < a)
    (ν : ProbabilityMeasure SpinConfiguration) {n : ℕ} (f : Test 2 n) :
    Integrable (fun σ => latticeSample c a σ f) ν.toMeasure := by
  obtain ⟨C, hC⟩ := latticeSample_bounded (c := c) ha f
  exact Integrable.of_bound (latticeSample_continuous ha c f).measurable.aestronglyMeasurable C
    (ae_of_all _ hC)

private theorem latticeSample_mul_reflect {a : ℝ} (ha : 0 < a)
    (c : ℝ) (σ : SpinConfiguration) {n m : ℕ} {f : Test 2 n} {g : Test 2 m}
    {h : Test 2 (n + m)} (hrel : OSTensorRelation f g h) :
    starRingEnd ℂ (latticeSample c a (σ ∘ latticeTimeReflection) f) *
      latticeSample c a σ g = latticeSample c a σ h := by
  let e : (Fin n → Site) × (Fin m → Site) ≃ (Fin (n + m) → Site) :=
    (Equiv.prodCongr (Equiv.piCongrRight fun _ => latticeTimeReflection)
      (Equiv.refl (Fin m → Site))).trans (Fin.appendEquiv n m)
  change star (∑' z, latticeSampleTerm c a (σ ∘ latticeTimeReflection) f z) *
    (∑' y, latticeSampleTerm c a σ g y) = ∑' z, latticeSampleTerm c a σ h z
  rw [tsum_star, tsum_mul_tsum_of_summable_norm]
  · rw [← e.tsum_eq (latticeSampleTerm c a σ h)]
    apply tsum_congr
    rintro ⟨z, y⟩
    have hleft (i : Fin n) : e (z, y) (Fin.castAdd m i) = latticeTimeReflection (z i) := by
      simp [e]
    have hright (i : Fin m) : e (z, y) (Fin.natAdd n i) = y i := by simp [e]
    have htwice (z : Site) : latticeTimeReflection (latticeTimeReflection z) = z :=
      latticeTimeReflection.left_inv z
    have hspin (x : Site) : spinValue (σ ∘ latticeTimeReflection) x =
        spinValue σ (latticeTimeReflection x) := rfl
    unfold latticeSampleTerm
    rw [hrel (fun i => latticePoint a (e (z, y) i))]
    simp only [Fin.prod_univ_add, hleft, hright, ← latticePoint_reflect,
      htwice, Complex.ofReal_mul, star_mul, Complex.star_def, Complex.conj_ofReal, hspin]
    ring
  · simpa only [norm_star] using summable_norm_latticeSampleTerm ha c (σ ∘ latticeTimeReflection) f
  · exact summable_norm_latticeSampleTerm ha c σ g

/-- For a positive-time sequence, the lattice OS sum equals the reflection form of
the corresponding continuous spin observable. The spin reflection
positivity inequality therefore applies to each cutoff. -/
theorem cutoffOsInnerProduct_nonnegative
    {ν : ProbabilityMeasure SpinConfiguration} (hspin : LatticeSpinReflectionPositive ν)
    (p : NormalizationProbe) {a : ℝ} (ha : 0 < a)
    (F : Borchers 2) (hF : ∀ n, IsPositiveTimeTest (F.funcs n))
    (H : (n m : ℕ) → ZeroTest 2 (n + m))
    (hH : ∀ n m, OSTensorRelation (F.funcs n) (F.funcs m) (H n m).val) :
    let q := osInnerProduct (fun n f => cutoffJointMoment ν p a n f.val) F F H
    q.im = 0 ∧ 0 ≤ q.re := by
  let c := (normalization ν p a)⁻¹
  let A (σ : SpinConfiguration) : ℂ :=
    ∑ n ∈ Finset.range (F.bound + 1), latticeSample c a σ (F.funcs n)
  have hAcont : Continuous A := by
    unfold A
    exact continuous_finsetSum _ fun n _ => latticeSample_continuous ha c (F.funcs n)
  have hAdepends (σ τ : SpinConfiguration)
      (hστ : ∀ z : Site, 0 < z 0 → σ z = τ z) : A σ = A τ := by
    unfold A
    exact Finset.sum_congr rfl fun n _ => latticeSample_depends ha (hF n) hστ
  have hq :
      osInnerProduct (fun n f => cutoffJointMoment ν p a n f.val) F F H =
        ∫ σ, starRingEnd ℂ (A (σ ∘ latticeTimeReflection)) * A σ ∂ν.toMeasure := by
    change (∑ n ∈ Finset.range (F.bound + 1), ∑ m ∈ Finset.range (F.bound + 1),
      ∫ σ, latticeSample c a σ (H n m).val ∂ν.toMeasure) = _
    have hinner (n : ℕ) : (∑ m ∈ Finset.range (F.bound + 1),
        ∫ σ, latticeSample c a σ (H n m).val ∂ν.toMeasure) =
        ∫ σ, ∑ m ∈ Finset.range (F.bound + 1), latticeSample c a σ (H n m).val ∂ν.toMeasure :=
      (integral_finsetSum _ fun m _ => latticeSample_integrable (c := c) ha ν (H n m).val).symm
    simp_rw [hinner]
    rw [← integral_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ =>
      latticeSample_integrable (c := c) ha ν (H n m).val]
    apply integral_congr_ae
    filter_upwards with σ
    simp only [A, map_sum, Finset.sum_mul, Finset.mul_sum, latticeSample_mul_reflect ha c σ (hH _ _)]
    exact Finset.sum_comm
  rw [hq]
  exact hspin A hAcont hAdepends

/-- Positive-time spin reflection positivity implies the OS axiom for the cutoff
joint moment family at every positive mesh. -/
theorem cutoffOsReflectionPositive
    {ν : ProbabilityMeasure SpinConfiguration} (hspin : LatticeSpinReflectionPositive ν)
    (p : NormalizationProbe) {a : ℝ} (ha : 0 < a) :
    OSReflectionPositive (fun n f => cutoffJointMoment ν p a n f.val) := by
  intro F hF
  choose H hH using fun n m => exists_osTensorRelation (hF n) (hF m)
  exact ⟨H, hH, cutoffOsInnerProduct_nonnegative hspin p ha F hF H hH⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
