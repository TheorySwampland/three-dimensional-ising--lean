module

public import UniqueCFT.Conformal.DistributionDivergence

/-! Test functions for the time-axis Ward identity. Variations are
compactly supported Schwartz functions, and only a single factor varies
in each term of the product rule. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D
open scoped ContDiff

variable {n : ℕ} {f g : Fin n → RealTest} {Δ : ℝ}

/-- Varying a test at the identity cannot enlarge its closed support. -/
theorem tsupport_timeWardVariation (Δ : ℝ) (u : RealTest) :
    tsupport (timeWardVariation Δ u) ⊆ tsupport (u : Point 2 → ℝ) := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra h
  apply hx
  simp only [timeWardVariation, fderiv_of_notMem_tsupport ℝ h,
    image_eq_zero_of_notMem_tsupport h, zero_apply, neg_zero, mul_zero, add_zero]

/-- A smooth compactly supported test has a Schwartz variation. -/
theorem exists_timeWardVariation (Δ : ℝ) (u : RealTest)
    (hu : HasCompactSupport (u : Point 2 → ℝ)) :
    ∃ v : RealTest, ∀ x, v x = timeWardVariation Δ u x := by
  have hc : HasCompactSupport (timeWardVariation Δ u) :=
    IsCompact.of_isClosed_subset hu (isClosed_tsupport _) (tsupport_timeWardVariation Δ u)
  have hf : ContDiff ℝ ∞ (fderiv ℝ (u : Point 2 → ℝ)) :=
    u.smooth'.fderiv_right (by simp)
  have hs : ContDiff ℝ ∞ (timeWardVariation Δ u) :=
    (hf.clm_apply contDiff_timeWardVector).neg.add
      ((contDiff_const.mul (contDiff_apply ℝ _ 0)).mul u.smooth')
  exact ⟨hc.toSchwartzMap hs, fun _ => rfl⟩

/-- A tensor product of smooth test functions is smooth. -/
theorem contDiff_wardProduct (f : Fin n → RealTest) : ContDiff ℝ ∞ (wardProduct f) :=
  contDiff_prod fun i _ => (f i).smooth'.comp (contDiff_apply ℝ _ i)

/-- The closed support of the tensor test lies in the product of the
individual closed supports. -/
theorem tsupport_wardProduct (f : Fin n → RealTest) :
    tsupport (wardProduct f) ⊆ {x : Config 2 n | ∀ i, x i ∈ tsupport (f i : Point 2 → ℝ)} := by
  refine closure_minimal ?_ ?_
  · intro x hx i
    change ∏ i, f i (x i) ≠ 0 at hx
    exact subset_tsupport _ (Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ _))
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => (isClosed_tsupport _).preimage (continuous_apply i)

theorem hasCompactSupport_wardProduct (hf : ∀ i, HasCompactSupport (f i : Point 2 → ℝ)) :
    HasCompactSupport (wardProduct f) :=
  (isCompact_pi_infinite hf).of_isClosed_subset (isClosed_tsupport _) (tsupport_wardProduct f)

/-- Times are distinct on each configuration touched by an admissible tensor. -/
theorem TimeSeparatedTest.injective (ht : TimeSeparatedTest f)
    {x : Config 2 n} (hx : x ∈ tsupport (wardProduct f)) : Function.Injective x := by
  intro i j h
  by_contra hij
  have hm := tsupport_wardProduct f hx
  exact ht hij (x i) (hm i) (x j) (hm j) (congrFun h 0)

/-- Replacing one insertion by its variation preserves time separation. -/
theorem TimeSeparatedTest.update (ht : TimeSeparatedTest f)
    (hg : ∀ i x, g i x = timeWardVariation Δ (f i) x) (k : Fin n) :
    TimeSeparatedTest (Function.update f k (g k)) := by
  have hsub (i : Fin n) :
      tsupport (Function.update f k (g k) i : Point 2 → ℝ) ⊆ tsupport (f i : Point 2 → ℝ) := by
    by_cases h : i = k
    · subst i
      rw [Function.update_self, (show (g k : Point 2 → ℝ) = _ from funext (hg k))]
      exact tsupport_timeWardVariation Δ _
    · rw [Function.update_of_ne h]
  intro i j hij x hx y hy
  exact ht hij x (hsub i hx) y (hsub j hy)

theorem hasCompactSupport_update (hf : ∀ i, HasCompactSupport (f i : Point 2 → ℝ))
    (hg : ∀ i x, g i x = timeWardVariation Δ (f i) x) (k i : Fin n) :
    HasCompactSupport (Function.update f k (g k) i : Point 2 → ℝ) := by
  by_cases h : i = k
  · subst i
    rw [Function.update_self, (show (g k : Point 2 → ℝ) = _ from funext (hg k))]
    exact IsCompact.of_isClosed_subset (hf k) (isClosed_tsupport _) (tsupport_timeWardVariation Δ _)
  · rw [Function.update_of_ne h]
    exact hf i

private theorem wardProduct_update (f : Fin n → RealTest) (g : RealTest)
    (x : Config 2 n) (i : Fin n) :
    wardProduct (Function.update f i g) x =
      (∏ j ∈ Finset.univ.erase i, f j (x j)) * g (x i) := by
  have he : (fun j => Function.update f i g j (x j)) =
      Function.update (fun j => f j (x j)) i (g (x i)) := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  rw [wardProduct, he, Finset.prod_update_of_mem (Finset.mem_univ i),
    Finset.sdiff_singleton_eq_erase, mul_comm]

private theorem fderiv_wardProduct (f : Fin n → RealTest) (x v : Config 2 n) :
    fderiv ℝ (wardProduct f) x v =
      ∑ i, (∏ j ∈ Finset.univ.erase i, f j (x j)) * fderiv ℝ (f i) (x i) (v i) := by
  have hf (i : Fin n) : HasFDerivAt (fun y : Config 2 n => f i (y i))
      ((fderiv ℝ (f i) (x i)).comp (ContinuousLinearMap.proj i)) x :=
    (f i).differentiable.differentiableAt.hasFDerivAt.comp x (hasFDerivAt_apply i x)
  unfold wardProduct
  rw [fderiv_finsetProd (𝕜 := ℝ) (u := Finset.univ) (x := x)
    (g := fun i (y : Config 2 n) => f i (y i)) (fun i _ =>
    (hf i).differentiableAt), sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [(hf i).fderiv]
  rfl

/-- The scalar test variation and the derivative of the entire product
agree after summing over the choice of the varied label. -/
theorem jointWardVariation_eq_sum (hg : ∀ i x, g i x = timeWardVariation Δ (f i) x)
    (x : Config 2 n) :
    jointWardVariation Δ (wardProduct f) x =
      ∑ i, wardProduct (Function.update f i (g i)) x := by
  rw [jointWardVariation, fderiv_wardProduct, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [wardProduct_update, hg, timeWardVariation, wardProduct,
    ← Finset.prod_erase_mul Finset.univ (fun j => f j (x j)) hi]
  ring

end UniqueCFT
end
