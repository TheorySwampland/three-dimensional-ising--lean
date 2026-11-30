module

public import NonzeroQFT.OSTensor
import Mathlib.Analysis.Normed.Group.Bounded

/-! Admissibility of compactly supported cluster tensors at large separation. -/

@[expose] public section

noncomputable section

namespace NonzeroQFT

open ConstructiveQFT.OsterwalderSchraderAxiom

open scoped ContDiff

private theorem spatialSquareSum_le (d : ℕ) (a : Point d) {R : ℝ}
    (ha : ‖a‖ ≤ R) : (∑ i : Fin d, (a (Fin.succ i)) ^ 2) ≤ (d : ℝ) * R ^ 2 := by
  calc
    _ ≤ ∑ _ : Fin d, R ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm a i.succ).trans ha) _
    _ = _ := by simp

private theorem not_mem_support_of_separated {d n m : ℕ}
    (f : Test d n) (g : Test d m) {Rf Rg : ℝ}
    (hRf : ∀ y ∈ tsupport (f : Config d n → ℂ), ‖y‖ ≤ Rf)
    (hRg : ∀ z ∈ tsupport (g : Config d m → ℂ), ‖z‖ ≤ Rg)
    (y : Config d n) (z : Config d m) (a : Point d) (i : Fin n) (j : Fin m)
    (hij : y i = z j) (hsep : Rf + Rg < ‖a‖) :
    y ∉ tsupport (f : Config d n → ℂ) ∨
      z - (fun _ => a) ∉ tsupport (g : Config d m → ℂ) := by
  by_cases hy : y ∈ tsupport (f : Config d n → ℂ)
  · refine Or.inr fun hz => hsep.not_ge ?_
    calc
      ‖a‖ = ‖y i - (z - (fun _ : Fin m => a)) j‖ := by rw [hij]; simp
      _ ≤ ‖y i‖ + ‖(z - (fun _ : Fin m => a)) j‖ := norm_sub_le _ _
      _ ≤ Rf + Rg := add_le_add ((norm_le_pi_norm y i).trans (hRf y hy))
        ((norm_le_pi_norm _ j).trans (hRg _ hz))
  · exact Or.inl hy

private theorem iteratedFDeriv_eq_zero_of_notMem_tsupport {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hx : x ∉ tsupport f) (k : ℕ) :
    iteratedFDeriv ℝ k f x = 0 :=
  Function.notMem_support.mp fun h => hx (support_iteratedFDeriv_subset k h)

/-- The translated tensor of two compactly supported diagonal-flat tests is diagonal-flat
once their supports are sufficiently separated in the spatial coordinates. -/
theorem exists_separated_cluster_tensor {d n m : ℕ} (f : ZeroTest d n) (g : ZeroTest d m)
    (hf : HasCompactSupport (f.val : Config d n → ℂ))
    (hg : HasCompactSupport (g.val : Config d m → ℂ)) :
    ∃ R : ℝ, 0 < R ∧ ∀ a : Point d, (∑ i : Fin d, (a (Fin.succ i)) ^ 2) > R ^ 2 →
      ∃ h : ZeroTest d (n + m), ∀ x, h.val x = f.val (fun i => x (Fin.castAdd m i)) *
        g.val (fun j => x (Fin.natAdd n j) - a) := by
  obtain ⟨Rf, hRf⟩ := hf.isBounded.exists_norm_le
  obtain ⟨Rg, hRg⟩ := hg.isBounded.exists_norm_le
  let R := Real.sqrt ((d : ℝ) * (Rf + Rg) ^ 2 + 1)
  have hR0 : 0 < R := by dsimp [R]; positivity
  refine ⟨R, hR0, fun a ha => ?_⟩
  have hsep : Rf + Rg < ‖a‖ := by
    by_contra! hna
    have h := spatialSquareSum_le d a hna
    rw [show R ^ 2 = (d : ℝ) * (Rf + Rg) ^ 2 + 1 from Real.sq_sqrt (by positivity)] at ha
    linarith
  let shift : Config d m := fun _ => a
  let e := configSplit d n m
  let left : Config d (n + m) →L[ℝ] Config d n :=
    (ContinuousLinearMap.fst ℝ _ _).comp e.toContinuousLinearMap
  let right : Config d (n + m) →L[ℝ] Config d m :=
    (ContinuousLinearMap.snd ℝ _ _).comp e.toContinuousLinearMap
  let gShift : Test d m := g.val.compSubConstCLM ℂ shift
  let tensor : Test d (n + m) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e (f.val.externalProduct gShift)
  have hleft (x : Config d (n + m)) (i : Fin n) : left x i = x (Fin.castAdd m i) :=
    configSplit_fst_apply d n m x i
  have hright (x : Config d (n + m)) (j : Fin m) : right x j = x (Fin.natAdd n j) :=
    configSplit_snd_apply d n m x j
  have hshift (k : ℕ) (z : Config d m) :
      iteratedFDeriv ℝ k gShift z = iteratedFDeriv ℝ k g.val (z - shift) :=
    iteratedFDeriv_comp_sub k shift z
  refine ⟨⟨tensor, ?_⟩, ?_⟩
  · rintro k x ⟨i, j, hij, hxy⟩
    change iteratedFDeriv ℝ k (fun y => f.val (left y) * gShift (right y)) x = 0
    refine iteratedFDeriv_mul_eq_zero_of_flat (f.val.smooth'.comp left.contDiff)
      (gShift.smooth'.comp right.contDiff) k ?_
    have hcross (i : Fin n) (j : Fin m) (hij : left x i = right x j) :
        (∀ l, iteratedFDeriv ℝ l (f.val ∘ left) x = 0) ∨
          ∀ l, iteratedFDeriv ℝ l (gShift ∘ right) x = 0 := by
      rcases not_mem_support_of_separated f.val g.val hRf hRg (left x) (right x) a i j hij hsep
        with hfout | hgout
      · left
        intro l
        exact iteratedFDeriv_comp_clm_eq_zero_of_flat (f.val.smooth _) left
          (iteratedFDeriv_eq_zero_of_notMem_tsupport hfout l)
      · right
        intro l
        apply iteratedFDeriv_comp_clm_eq_zero_of_flat (gShift.smooth _) right
        rw [hshift]
        exact iteratedFDeriv_eq_zero_of_notMem_tsupport hgout l
    rcases finSumFinEquiv.surjective i with ⟨i', rfl⟩
    rcases finSumFinEquiv.surjective j with ⟨j', rfl⟩
    rcases i' with u | u <;> rcases j' with v | v <;>
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] at hij hxy
    · left
      intro l
      apply iteratedFDeriv_comp_clm_eq_zero_of_flat (f.val.smooth _) left
      exact f.property l (left x) ⟨u, v, fun huv => hij (congrArg (Fin.castAdd m) huv), by
        simpa only [hleft] using hxy⟩
    · exact hcross u v (by simpa only [hleft, hright] using hxy)
    · exact hcross v u (by simpa only [hleft, hright] using hxy.symm)
    · right
      intro l
      apply iteratedFDeriv_comp_clm_eq_zero_of_flat (gShift.smooth _) right
      rw [hshift]
      refine g.property l (right x - shift) ⟨u, v, fun huv => hij (congrArg (Fin.natAdd n) huv), ?_⟩
      have huv : right x u = right x v := by simpa only [hright] using hxy
      change right x u - a = right x v - a
      rw [huv]
  · intro x
    change f.val (left x) * g.val (right x - shift) = _
    rfl

end NonzeroQFT
