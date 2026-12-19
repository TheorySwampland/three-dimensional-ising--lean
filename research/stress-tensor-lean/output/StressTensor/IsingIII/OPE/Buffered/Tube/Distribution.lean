module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Distribution.Graph

/-! A continuous Wightman pairing on product tests fixes a unique
continuous Hilbert-valued distribution. The norm of a vector difference
is determined by the joint test difference, even before extending. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open Filter QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n m : ℕ}

/-- Product-test identities for two continuous distributions extend to
arbitrary joint tests, without any relation between their arities. -/
theorem joint_gram (V : Test 2 n →L[ℂ] H) (U : Test 2 m →L[ℂ] H)
    (W : Test 2 (n+m) →L[ℂ] ℂ)
    (h : ∀ (f : Fin n → RealTest) (g : Fin m → RealTest) (F : Test 2 n) (G : Test 2 m),
      (∀ x, F x = ((∏ i, f i (x i) : ℝ) : ℂ)) →
      (∀ x, G x = ((∏ i, g i (x i) : ℝ) : ℂ)) →
      ⟪V F,U G⟫_ℂ = W (F.conjTensorProduct G))
    (F : Test 2 n) (G : Test 2 m) : ⟪V F,U G⟫_ℂ = W (F.conjTensorProduct G) :=
  Distribution.graph_gram (v := fun _ A => V A) (w := fun _ B => U B) W h
    (Distribution.graph_of_map _ V (fun _ _ _ => rfl) F)
    (Distribution.graph_of_map _ U (fun _ _ _ => rfl) G)

variable [CompleteSpace H]

namespace Distribution

private theorem extension (v : Values n H) (W : Test 2 (n+n) →L[ℂ] ℂ)
    (hW : ∀ (F : Test 2 n) (x : H), (F,x) ∈ graph v → ⟪x,x⟫_ℂ = W (F.conjTensorProduct F)) :
    ∃! V : Test 2 n →L[ℂ] H, ∀ (f : Fin n → RealTest) (F : Test 2 n),
      (∀ x, F x = ((∏ i, f i (x i) : ℝ) : ℂ)) → V F = v f F := by
  let q := fun F : Test 2 n => Real.sqrt (W (F.conjTensorProduct F)).re
  have hq : Continuous q := Real.continuous_sqrt.comp (Complex.continuous_re.comp
    ((pairing_continuous (n := n) (m := n) W).comp (continuous_id.prodMk continuous_id)))
  have hzero : q 0 = 0 := by simp [q]
  have hdiff {F G : Test 2 n} {x y : H} (hx : (F,x) ∈ graph v) (hy : (G,y) ∈ graph v) :
      ‖x - y‖ = q (F - G) := by
    unfold q
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hW (F-G) (x-y) ((graph v).sub_mem hx hy)]
    rfl
  have uniq {F : Test 2 n} {x y : H} (hx : (F,x) ∈ graph v) (hy : (F,y) ∈ graph v) :
      x = y := by
    have he := hdiff hx hy
    rw [sub_self, hzero] at he
    exact sub_eq_zero.mp (norm_eq_zero.mp he)
  have hex (F : Test 2 n) : ∃ x : H, (F,x) ∈ graph v := by
    obtain ⟨p,u,hp,hu⟩ := graph_approx v F
    have hc : CauchySeq u := by
      rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
      have h₁ := hp.comp (tendsto_fst (g := (atTop : Filter ℕ)))
      have h₂ := hp.comp (tendsto_snd (f := (atTop : Filter ℕ)))
      have ht := (hq.tendsto _).comp (h₁.sub h₂)
      rw [sub_self, hzero] at ht
      refine ht.congr fun i => ?_
      rw [dist_eq_norm]
      exact (hdiff (hu i.1) (hu i.2)).symm
    obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨x,(graph_closed v).mem_of_tendsto (hp.prodMk_nhds hx) (Eventually.of_forall hu)⟩
  choose L hL using hex
  have hc : Continuous L := by
    refine continuous_iff_continuousAt.mpr fun F => ?_
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hsub : Tendsto (fun G : Test 2 n => G - F) (𝓝 F) (𝓝 (F-F)) :=
      (continuous_id.sub continuous_const).tendsto F
    have ht := (hq.tendsto (F-F)).comp hsub
    rw [sub_self, hzero] at ht
    exact ht.congr fun G => (hdiff (hL G) (hL F)).symm
  let V : Test 2 n →L[ℂ] H := {
    toFun := L
    map_add' := fun F G => uniq (hL (F+G)) ((graph v).add_mem (hL F) (hL G))
    map_smul' := fun c F => uniq (hL (c • F)) ((graph v).smul_mem c (hL F))
    cont := hc }
  refine ⟨V,fun f F hf => uniq (hL F) (graph_mem v f F hf),?_⟩
  intro U hU
  exact ContinuousLinearMap.ext fun F => uniq (graph_of_map v U hU F) (hL F)

end Distribution

/-- The real product vectors determine one complex-linear continuous
distribution in the prescribed Hilbert space. The Gram identity alone
controls all null relations and all limiting operations. -/
theorem existsUnique_joint (φ : (Fin n → RealTest) → H) (W : Test 2 (n+n) →L[ℂ] ℂ)
    (h : ∀ (f g : Fin n → RealTest) (F G : Test 2 n),
      (∀ x, F x = ((∏ i, f i (x i) : ℝ) : ℂ)) →
      (∀ x, G x = ((∏ i, g i (x i) : ℝ) : ℂ)) →
      ⟪φ f,φ g⟫_ℂ = W (F.conjTensorProduct G)) :
    ∃! V : Test 2 n →L[ℂ] H, ∀ (f : Fin n → RealTest) (F : Test 2 n),
      (∀ x, F x = ((∏ i, f i (x i) : ℝ) : ℂ)) → V F = φ f := by
  refine Distribution.extension (fun f _ => φ f) W ?_
  intro F x hx
  exact Distribution.graph_gram (v := fun f _ => φ f) (w := fun g _ => φ g) W h hx hx

end StressTensor.IsingIII.OPE.Buffered.Tube
end
