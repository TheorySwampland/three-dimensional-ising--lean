module

public import UniqueCFT.Conformal.Tube.Velocity

/-! Evaluating the transposed operator on pure real tensor tests.
Each diagonal derivative of the real-time velocity equals the time
coordinate. Their sum accounts for the coefficient Δ - 3. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Tube

open Diamond QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ContDiff

variable {n : ℕ} {f : Fin n → RealTest} {u : Test 2 n}

/-- A compact real Schwartz test has a Schwartz variation. -/
theorem exists_variation (Δ : ℝ) (g : RealTest) (hg : HasCompactSupport (g : Point 2 → ℝ)) :
    ∃ h : RealTest, ∀ x, h x = realTimeVariation Δ g x := by
  have hsub : tsupport (realTimeVariation Δ g) ⊆ tsupport (g : Point 2 → ℝ) := by
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro x hx
    by_contra h
    apply hx
    simp only [realTimeVariation, fderiv_of_notMem_tsupport ℝ h, image_eq_zero_of_notMem_tsupport h,
      zero_apply, neg_zero, mul_zero, add_zero]
  have hc := IsCompact.of_isClosed_subset hg (isClosed_tsupport _) hsub
  have hd : ContDiff ℝ ∞ (fderiv ℝ (g : Point 2 → ℝ)) := g.smooth'.fderiv_right (by simp)
  have hv : ContDiff ℝ ∞ realTimeVector := by unfold realTimeVector minkowski; fun_prop
  have hs : ContDiff ℝ ∞ (realTimeVariation Δ g) :=
    (hd.clm_apply hv).neg.add ((contDiff_const.mul (contDiff_apply ℝ _ 0)).mul g.smooth')
  exact ⟨HasCompactSupport.toSchwartzMap hc hs, fun _ => rfl⟩

private theorem velocity_diagonal (y : Point 2) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => realTimeVector (y + t • Pi.single j 1) j) (y 0) 0 := by
  have ht := hasDerivAt_id' (0 : ℝ)
  cases j using Fin.cases with
  | zero =>
    simp only [realTimeVector_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), mul_one, mul_zero, add_zero]
    convert ((((ht.const_add (y 0)).pow 2).add_const (y 1 ^ 2)).add_const (y 2 ^ 2)).div_const 2
      using 1
    ring
  | succ j =>
    simp only [realTimeVector_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_same, Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm, mul_one, mul_zero, add_zero]
    simpa using (ht.const_add (y j.succ)).const_mul (y 0)

private def others (f : Fin n → RealTest) (x : Config 2 n) (i : Fin n) : ℂ :=
  ∏ k ∈ Finset.univ.erase i, (f k (x k) : ℂ)

private theorem product_at (hu : ∀ x, u x = ∏ k, (f k (x k) : ℂ))
    (x : Config 2 n) (i : Fin n) : u x = others f x i * f i (x i) := by
  rw [hu, others, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

private theorem testDeriv_product
    (hu : ∀ x, u x = ∏ k, (f k (x k) : ℂ)) (x : Config 2 n) (i : Fin n) (j : Fin 3) :
    testDeriv i j (velocityTest i j u) x =
      (x i 0 : ℂ) * u x + (realTimeVector (x i) j : ℂ) *
        (others f x i * (fderiv ℝ (f i) (x i) (Pi.single j 1) : ℂ)) := by
  let γ := fun t : ℝ => x + t • basis i j
  let y := fun t : ℝ => x i + t • (Pi.single j (1 : ℝ) : Point 2)
  have hγ : HasDerivAt γ (basis i j) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (basis i j)).const_add x
  have hy : HasDerivAt y (Pi.single j 1) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const
      (Pi.single j (1 : ℝ) : Point 2)).const_add (x i)
  have h0 : γ 0 = x := by simp [γ]
  have hγi (t : ℝ) : γ t i = y t := by simp [γ, basis, y]
  have ho (t : ℝ) : others f (γ t) i = others f x i := by
    apply Finset.prod_congr rfl
    intro k hk
    simp [γ, basis, (Finset.mem_erase.mp hk).1]
  have hs := (velocityTest i j u).hasFDerivAt (γ 0) |>.comp_hasDerivAt 0 hγ
  rw [h0] at hs
  apply hs.unique
  have he : (velocityTest i j u : Config 2 n → ℂ) ∘ γ = fun t =>
      (realTimeVector (y t) j : ℂ) * (others f x i * (f i (y t) : ℂ)) := by
    funext t
    rw [Function.comp_apply, velocityTest_apply, product_at hu _ i, ho, hγi]
  rw [he, product_at hu x i]
  have hfd := (f i).hasFDerivAt (y 0) |>.comp_hasDerivAt 0 hy
  have hfv := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hfd
  have hv := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (velocity_diagonal (x i) j)
  simpa only [Function.comp_def, y, zero_smul, add_zero, Complex.ofRealCLM_apply] using!
    hv.mul (hfv.const_mul (others f x i))

/-- Varying one label of a product test is exactly the joint formal
transpose at that label. -/
theorem transpose_product (Δ : ℝ) (hu : ∀ x, u x = ∏ k, (f k (x k) : ℂ))
    (i : Fin n) {g : RealTest} (hg : ∀ y, g y = realTimeVariation Δ (f i) y)
    (x : Config 2 n) :
    transpose Δ i u x = ∏ k, (Function.update f i g k (x k) : ℂ) := by
  have hprod : (∏ k, (Function.update f i g k (x k) : ℂ)) = others f x i * g (x i) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  have hv : ∑ j : Fin 3, realTimeVector (x i) j • (Pi.single j (1 : ℝ) : Point 2) =
      realTimeVector (x i) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hd := congrArg (fderiv ℝ (f i) (x i)) hv
  simp only [map_sum, map_smul, smul_eq_mul] at hd
  rw [hprod, hg, realTimeVariation, ← hd]
  simp only [transpose, sub_apply, smul_apply, smul_eq_mul, coord_apply, add_apply,
    testDeriv_product hu, product_at hu x i, Fin.sum_univ_three]
  push_cast
  ring

end UniqueCFT.Tube
end
