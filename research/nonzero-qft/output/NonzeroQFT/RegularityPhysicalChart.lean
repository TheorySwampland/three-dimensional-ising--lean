module

public import NonzeroQFT.RegularityReachableLine
public import NonzeroQFT.RegularitySuffixBasis

/-! Uniform holomorphic charts in the original physical displacement coordinates. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom Set Metric Filter
open scoped Topology Classical

/-- Include a real configuration in the complex configuration space coordinatewise. -/
def complexifyConfig {n : ℕ} (x : Config 2 n) : Fin n → Fin 3 → ℂ :=
  fun a i => (x a i : ℂ)

@[simp] theorem complexifyConfig_zero (n : ℕ) :
    complexifyConfig (0 : Config 2 n) = 0 := by
  funext a i
  simp [complexifyConfig]

@[simp] theorem complexifyConfig_add {n : ℕ} (x y : Config 2 n) :
    complexifyConfig (x + y) = complexifyConfig x + complexifyConfig y := by
  funext a i
  simp [complexifyConfig]

@[simp] theorem complexifyConfig_smul {n : ℕ} (t : ℝ) (x : Config 2 n) :
    complexifyConfig (t • x) = (t : ℂ) • complexifyConfig x := by
  funext a i
  simp [complexifyConfig]

private theorem norm_pi_ofReal {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖fun i => (x i : ℂ)‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa only [Complex.norm_real] using norm_le_pi_norm x i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    simpa only [Complex.norm_real] using norm_le_pi_norm (fun i => (x i : ℂ)) i

@[simp] theorem norm_complexifyConfig {n : ℕ} (x : Config 2 n) :
    ‖complexifyConfig x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro a
    change ‖fun i => (x a i : ℂ)‖ ≤ ‖x‖
    rw [norm_pi_ofReal]
    exact norm_le_pi_norm x a
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro a
    rw [← norm_pi_ofReal (x a)]
    exact norm_le_pi_norm (complexifyConfig x) a

/-- Complexify the rows of a real linear map on the physical configuration space. -/
def complexifyConfigMap {n : ℕ} {ι : Type*} [Fintype ι]
    (L : Config 2 n →L[ℝ] (ι → ℝ)) : (Fin n → Fin 3 → ℂ) →L[ℂ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun i => ∑ a : Fin n, ∑ j : Fin 3,
    (L (Pi.single a (Pi.single j 1)) i : ℂ) •
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => Fin 3 → ℂ) a))

@[simp] theorem complexifyConfigMap_apply_complexifyConfig {n : ℕ} {ι : Type*} [Fintype ι]
    (L : Config 2 n →L[ℝ] (ι → ℝ)) (x : Config 2 n) :
    complexifyConfigMap L (complexifyConfig x) = fun i => (L x i : ℂ) := by
  have hx : (∑ a : Fin n, ∑ j : Fin 3, (x a j) • (Pi.single a (Pi.single j 1) : Config 2 n)) = x := by
    funext a i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Ne.symm hji]
      · simp
    · intro b _ hba
      exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hba]
    · simp
  funext i
  change (∑ a : Fin n, ∑ j : Fin 3, (L (Pi.single a (Pi.single j 1)) i : ℂ) •
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => Fin 3 → ℂ) a)))
      (complexifyConfig x) = _
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, complexifyConfig, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  apply congrArg Complex.ofReal
  calc
    _ = L (∑ a : Fin n, ∑ j : Fin 3, (x a j) • (Pi.single a (Pi.single j 1) : Config 2 n)) i := by
      simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    _ = L x i := by rw [hx]

/-- In the coordinate order of the centers, the suffix-increment basis consists
of individual strict physical cuts. -/
theorem DistinctAxisProjections.exists_strictCutIncrementEquiv {n : ℕ} {x : Config 2 n}
    (hx : DistinctAxisProjections x) :
    ∃ rank : Fin 3 → Equiv.Perm (Fin n),
      ∀ p : Fin 3 × Fin n, IsStrictCutGenerator x (cutIncrementEquiv rank (Pi.single p 1)) := by
  obtain ⟨rank, hRank⟩ := hx.exists_rank
  refine ⟨rank, fun p => ?_⟩
  obtain ⟨i, k⟩ := p
  obtain ⟨t, hL, hU⟩ := exists_strict_rank_cut (fun a => x a i) (rank i) (hRank i) k
  have ht (a : Fin n) : x a i ≠ t := by
    by_cases hk : k ≤ rank i a
    · exact (hU a hk).ne'
    · exact (hL a hk).ne
  have heq : cutIncrementEquiv rank (Pi.single (i, k) 1) =
      fun a => if t < x a i then Pi.single i 1 else 0 := by
    have he := cutIncrementEquiv_add_single rank 0 i k (1 : ℝ)
    rw [configurationSuffixShift_eq_add] at he
    simp only [one_smul, zero_add, map_zero, Pi.zero_apply] at he
    rw [he]
    funext a
    by_cases ha : k ≤ rank i a
    · simp [Fin.le_def.mp ha, hU a ha]
    · simp [lt_of_not_ge ha, not_lt.mpr (hL a ha).le]
  rw [heq]
  exact IsStrictCutGenerator.coordinate i t ht

/-- The strict cuts at an ordered configuration already span all physical directions. -/
theorem DistinctAxisProjections.strictCutSpan_eq_top {n : ℕ} {x : Config 2 n}
    (hx : DistinctAxisProjections x) : strictCutSpan x = ⊤ := by
  obtain ⟨rank, hE⟩ := hx.exists_strictCutIncrementEquiv
  let b := (Pi.basisFun ℝ (Fin 3 × Fin n)).map (cutIncrementEquiv rank).toLinearEquiv
  apply top_unique
  rw [← b.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨p, rfl⟩
  simpa only [b, Module.Basis.map_apply, Pi.basisFun_apply, ContinuousLinearEquiv.coe_toLinearEquiv,
    Set.mem_ofPred_eq] using hE p

/-- At an ordered configuration, the smoothed moments have a joint complex extension
in the original label-coordinate displacements. Its radius and bound work for
all nearby base configurations and sufficiently small positive smearing radii. -/
theorem IsProbeTangent.exists_mollifiedMoment_physical_extension {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    {n : ℕ} {x : Config 2 n} (hx : DistinctAxisProjections x) :
    ∃ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ y : Config 2 n, dist y x ≤ η →
      ∀ ε (he : 0 < ε), ε ≤ η → ∃ G : (Fin n → Fin 3 → ℂ) → ℂ,
        AnalyticOnNhd ℂ G (ball 0 ρ) ∧ (∀ z ∈ ball 0 ρ, ‖G z‖ ≤ B) ∧
        ∀ u ∈ ball (0 : Config 2 n) ρ,
          G (complexifyConfig u) = (mollifiedMoment μ (y + u) ε he : ℂ) := by
  by_cases hn : n = 0
  · subst n
    let c : ℂ := mixedMoment μ (fun j : Fin 0 => Fin.elim0 j)
    refine ⟨1, zero_lt_one, 1, zero_lt_one, ‖c‖, norm_nonneg c,
      fun y hy ε he hε => ⟨fun _ => c, fun _ _ => analyticAt_const, fun _ _ => le_rfl, fun u _ => ?_⟩⟩
    exact congrArg (fun f : Fin 0 → RealTest => (mixedMoment μ f : ℂ))
      (funext fun j => Fin.elim0 j)
  have : Nonempty (Fin 3 × Fin n) := ⟨(0, ⟨0, Nat.pos_of_ne_zero hn⟩)⟩
  obtain ⟨rank, hgen⟩ := hx.exists_strictCutIncrementEquiv
  obtain ⟨M, hm, _⟩ := ht.exists_separatedJointRepresentation
  let E := cutIncrementEquiv rank
  have hdir (p : Fin 3 × Fin n) : HasLocalMomentDirection μ x (E (Pi.single p 1)) :=
    IsStrictCutGenerator.hasLocalMomentDirection ht hx.injective (hgen p)
  obtain ⟨η, hη, r, hr, B, hB, H⟩ :=
    exists_mollifiedMoment_partial_extension hm x E.toContinuousLinearMap hdir
  let W := complexifyConfigMap E.symm.toContinuousLinearMap
  have hW₀ : W 0 = 0 := map_zero _
  have hnear : W ⁻¹' ball 0 r ∈ 𝓝 0 :=
    W.continuous.continuousAt.preimage_mem_nhds (by rw [hW₀]; exact ball_mem_nhds _ hr)
  obtain ⟨ρ, hρ, hW⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨η, hη, ρ, hρ, B, hB, fun y hy ε he hε => ?_⟩
  obtain ⟨G, hG, hbound, htrace⟩ := H y hy ε he hε
  refine ⟨G ∘ W, fun z hz => (hG _ (hW hz)).comp (W.analyticAt _),
    fun z hz => hbound _ (hW hz), fun u hu => ?_⟩
  have hcomplex : complexifyConfig u ∈ ball 0 ρ := by
    simpa only [mem_ball_zero_iff, norm_complexifyConfig] using hu
  have hWu : W (complexifyConfig u) ∈ ball 0 r := hW hcomplex
  have hcomplex' : (fun p => (E.symm u p : ℂ)) ∈ ball 0 r := by
    simpa only [W, complexifyConfigMap_apply_complexifyConfig, ContinuousLinearEquiv.coe_coe] using hWu
  have hu' : E.symm u ∈ ball 0 r := by
    simpa only [mem_ball_zero_iff, norm_pi_ofReal] using hcomplex'
  simpa only [Function.comp_apply, W, complexifyConfigMap_apply_complexifyConfig,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using htrace _ hu'

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
