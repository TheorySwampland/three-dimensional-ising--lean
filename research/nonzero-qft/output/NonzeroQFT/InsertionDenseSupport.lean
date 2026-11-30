module

public import NonzeroQFT.InsertionPointProbe
public import NonzeroQFT.SpectralPacketSupport
import NonzeroQFT.EuclideanTranslationTest
import NonzeroQFT.OS
import NonzeroQFT.OSSymmetry

/-! Strictly positive compact probes suffice to generate the OS Hilbert completion. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open Filter OsterwalderSchraderAxiom Set
open scoped InnerProductSpace Topology

variable {μ : FieldLaw} {m : FieldMirror} {M : MomentDistribution}

private theorem continuous_shifted_mixedMoment (hM : RepresentsFieldMoments μ M)
    {k : ℕ} (f : Fin k → RealTest) :
    Continuous (fun w : Config 2 k => (mixedMoment μ (fun j => shiftProbe (w j) (f j)) : ℂ)) := by
  obtain ⟨_, T, hT, _⟩ := hM k f
  have htranslated (w : Config 2 k) : IsRealTensor (fun j => shiftProbe (w j) (f j))
      (T.compSubConstCLM ℝ w) := by
    intro x
    rw [SchwartzMap.compSubConstCLM_apply, hT]
    rfl
  exact ((M k).continuous.comp (continuous_schwartz_shift T)).congr
    (fun w => hM.apply_realTensor (htranslated w))

private theorem shiftProbe_zero (f : RealTest) : shiftProbe 0 f = f := by
  ext x
  simp

private theorem re_inner_self {D : Datum μ m} (w : Hilbert D) :
    (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := by
  simpa only [RCLike.re_eq_complex_re] using (inner_self_eq_norm_sq (𝕜 := ℂ) w)

private theorem reflect_shiftProbe (m : FieldMirror) (v : Point 2) (hv : m.reflect v = -v)
    (t : ℝ) (f : RealTest) :
    m.reflectTest (shiftProbe (t • v) f) = shiftProbe (-(t • v)) (m.reflectTest f) := by
  ext x
  simp only [FieldMirror.reflectTest_apply, shiftProbe_apply, map_sub, map_neg, map_smul,
    hv, smul_neg, neg_neg]

/-- Small common forward translations approximate an OS word by probe tuples whose
compact supports are strictly in the open positive side. -/
theorem exists_strictProbeTuple_tendsto (D : Datum μ m) (hM : RepresentsFieldMoments μ M)
    {v : Point 2} (hv : PacketNormal m v) {k : ℕ} (f : Fin k → Probe m) :
    ∃ g : ℕ → Fin k → Probe m,
      (∀ n j, tsupport ((g n j).val : Point 2 → ℝ) ⊆ {x | 0 < m.level x}) ∧
      Tendsto (fun n => (word D (wordOfProbes (g n)) : Hilbert D)) atTop
        (𝓝 (word D (wordOfProbes f) : Hilbert D)) := by
  let t (n : ℕ) := (1 / 2 : ℝ)^n
  have ht (n : ℕ) : 0 < t n := pow_pos (by norm_num) _
  have ht₀ : Tendsto t atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let g (n : ℕ) (j : Fin k) := shift hv.isForwardNormal (ht n).le (f j)
  refine ⟨g, ?_, ?_⟩
  · intro n j
    have hsupport : tsupport ((g n j).val : Point 2 → ℝ) ⊆
        {x | t n * m.level v ≤ m.level x} := by
      apply closure_minimal _ (isClosed_le continuous_const m.continuous_level)
      intro x hx
      apply le_of_not_ge
      intro h
      apply hx
      change shiftProbe (t n • v) (f j).val x = 0
      rw [shiftProbe_apply]
      apply (f j).property.2
      rw [hv.level_sub, hv.level_smul]
      linarith
    exact hsupport.trans fun x hx => (mul_pos (ht n) hv.positive).trans_le hx
  · let u := (word D (wordOfProbes f) : Hilbert D)
    let w := fun n => (word D (wordOfProbes (g n)) : Hilbert D)
    let F := Fin.append (fun j => m.reflectTest (f j).val) (fun j => (f j).val)
    let a (p : ℝ × ℝ) : Config 2 (k + k) :=
      Fin.append (fun _ : Fin k => -(p.1 • v)) (fun _ : Fin k => p.2 • v)
    let G (p : ℝ × ℝ) : ℂ := mixedMoment μ (fun j => shiftProbe (a p j) (F j))
    have ha : Continuous a := by
      apply continuous_pi
      refine Fin.addCases (fun i => ?_) (fun j => ?_)
      · simp only [a, Fin.append_left]
        fun_prop
      · simp only [a, Fin.append_right]
        fun_prop
    have hG : Continuous G := (continuous_shifted_mixedMoment hM F).comp ha
    have hG₀ : G (0, 0) = ⟪u, u⟫_ℂ := by
      rw [inner_wordOfProbes]
      have h0 : (fun j => shiftProbe (a (0, 0) j) (F j)) = F := by
        funext j
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simp only [a, Fin.append_left, zero_smul, neg_zero, shiftProbe_zero]
        · simp only [a, Fin.append_right, zero_smul, shiftProbe_zero]
      dsimp only [G]
      rw [h0]
    have hself (n : ℕ) : G (t n, t n) = ⟪w n, w n⟫_ℂ := by
      rw [inner_wordOfProbes]
      dsimp only [G]
      apply congrArg (fun f : Fin (k + k) → RealTest => (mixedMoment μ f : ℂ))
      funext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [a, F, Fin.append_left, g, shift, reflect_shiftProbe m v hv.reflected]
      · simp only [a, F, Fin.append_right, g, shift]
    have hcross (n : ℕ) : G (t n, 0) = ⟪w n, u⟫_ℂ := by
      rw [inner_wordOfProbes]
      dsimp only [G]
      apply congrArg (fun f : Fin (k + k) → RealTest => (mixedMoment μ f : ℂ))
      funext j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [a, F, Fin.append_left, g, shift, reflect_shiftProbe m v hv.reflected]
      · simp only [a, F, Fin.append_right, zero_smul, shiftProbe_zero]
    have hleft : Tendsto (fun n => ‖w n‖ ^ 2) atTop (𝓝 (‖u‖ ^ 2)) := by
      have h := (Complex.continuous_re.tendsto (G (0, 0))).comp
        ((hG.tendsto (0, 0)).comp (ht₀.prodMk_nhds ht₀))
      simpa only [Function.comp_def, hself, hG₀, re_inner_self] using h
    have hmiddle : Tendsto (fun n => (⟪w n, u⟫_ℂ).re) atTop (𝓝 (‖u‖ ^ 2)) := by
      have h := (Complex.continuous_re.tendsto (G (0, 0))).comp
        ((hG.tendsto (0, 0)).comp (ht₀.prodMk_nhds tendsto_const_nhds))
      simpa only [Function.comp_def, hcross, hG₀, re_inner_self] using h
    have hsq : Tendsto (fun n => dist (w n) u ^ 2) atTop (𝓝 0) := by
      have hz : ‖u‖ ^ 2 - 2 * ‖u‖ ^ 2 + ‖u‖ ^ 2 = (0 : ℝ) := by ring
      rw [← hz]
      simpa only [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), RCLike.re_eq_complex_re] using
        (hleft.sub (hmiddle.const_mul 2)).add tendsto_const_nhds
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Function.comp_def, Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq

/-- A subspace containing all strictly positive compact words in its closure is dense. -/
theorem dense_of_strictProbeTuple_mem_closure (D : Datum μ m) (hM : RepresentsFieldMoments μ M)
    {v : Point 2} (hv : PacketNormal m v) (S : Submodule ℂ (Hilbert D))
    (hS : ∀ {k : ℕ} (f : Fin k → Probe m),
      (∀ j, tsupport ((f j).val : Point 2 → ℝ) ⊆ {x | 0 < m.level x}) →
      (word D (wordOfProbes f) : Hilbert D) ∈ S.topologicalClosure) :
    Dense (S : Set (Hilbert D)) := by
  have hall (u : Word m) : (word D u : Hilbert D) ∈ S.topologicalClosure := by
    let f : Fin u.length → Probe m := u.get
    have hword : wordOfProbes f = u := List.ofFn_get ..
    rw [← hword]
    obtain ⟨g, hg, ht⟩ := exists_strictProbeTuple_tendsto D hM hv f
    exact S.isClosed_topologicalClosure.mem_of_tendsto ht
      (Eventually.of_forall fun j => hS (g j) (hg j))
  have hpolynomial (P : Word m →₀ ℂ) : (polynomial D P : Hilbert D) ∈ S.topologicalClosure := by
    induction P using Finsupp.induction_linear with
    | zero => simp
    | add P Q hP hQ =>
        simpa only [map_add, UniformSpace.Completion.coe_add] using add_mem hP hQ
    | single u c =>
        rw [← Finsupp.smul_single_one, map_smul, UniformSpace.Completion.coe_smul]
        exact Submodule.smul_mem _ _ (hall u)
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
  exact Set.eq_univ_of_forall fun x => (denseRange_polynomial D).induction_on x
    S.isClosed_topologicalClosure hpolynomial

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
