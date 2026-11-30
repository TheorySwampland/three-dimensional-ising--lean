module

public import ConstructiveQFT.OsterwalderSchraderAxiom.ScalarField
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-! External Schwartz products and their pullbacks along block configurations. -/

@[expose] public section

noncomputable section

open scoped ContDiff SchwartzMap

namespace SchwartzMap

variable {D E F A : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedRing A] [NormedAlgebra ℝ A]

private theorem norm_iteratedFDeriv_comp_le_of_norm_le_one
    (f : SchwartzMap E A) (L : D →L[ℝ] E) (hL : ‖L‖ ≤ 1) (n : ℕ) (x : D) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right (f.smooth ⊤) x (mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

/-- The external product of two Schwartz functions on separate variables. -/
def externalProduct (f : SchwartzMap E A) (g : SchwartzMap F A) : SchwartzMap (E × F) A where
  toFun x := f x.1 * g x.2
  smooth' := by
    have hf : ContDiff ℝ ∞ (fun y : E × F => f y.1) := f.smooth'.comp contDiff_fst
    have hg : ContDiff ℝ ∞ (fun y : E × F => g y.2) := g.smooth'.comp contDiff_snd
    exact hf.mul hg
  decay' k n := by
    let Cf := 2 ^ k * (Finset.Iic (k, n)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f
    let Cg := 2 ^ k * (Finset.Iic (k, n)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) g
    refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (Cf * Cg), ?_⟩
    intro x
    have hf : ContDiff ℝ ∞ (fun y : E × F => f y.1) := f.smooth'.comp contDiff_fst
    have hg : ContDiff ℝ ∞ (fun y : E × F => g y.2) := g.smooth'.comp contDiff_snd
    have hw : ‖x‖ ^ k ≤ (1 + ‖x.1‖) ^ k * (1 + ‖x.2‖) ^ k := by
      rw [← mul_pow, Prod.norm_def]
      apply pow_le_pow_left₀ (by positivity)
      rw [max_le_iff]
      have h := mul_nonneg (norm_nonneg x.1) (norm_nonneg x.2)
      constructor <;> nlinarith [norm_nonneg x.1, norm_nonneg x.2]
    refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le hf hg x (by simp)) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hif : i ≤ n := Finset.mem_range_succ_iff.mp hi
    have hf' : ‖iteratedFDeriv ℝ i (fun y : E × F => f y.1) x‖ ≤
        ‖iteratedFDeriv ℝ i f x.1‖ :=
      norm_iteratedFDeriv_comp_le_of_norm_le_one f _ (ContinuousLinearMap.norm_fst_le ℝ E F) _ _
    have hg' : ‖iteratedFDeriv ℝ (n - i) (fun y : E × F => g y.2) x‖ ≤
        ‖iteratedFDeriv ℝ (n - i) g x.2‖ :=
      norm_iteratedFDeriv_comp_le_of_norm_le_one g _ (ContinuousLinearMap.norm_snd_le ℝ E F) _ _
    have hCf : (1 + ‖x.1‖) ^ k * ‖iteratedFDeriv ℝ i f x.1‖ ≤ Cf :=
      one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, n)) le_rfl hif f x.1
    have hCg : (1 + ‖x.2‖) ^ k * ‖iteratedFDeriv ℝ (n - i) g x.2‖ ≤ Cg :=
      one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, n)) le_rfl (Nat.sub_le n i) g x.2
    calc
      _ ≤ ((1 + ‖x.1‖) ^ k * (1 + ‖x.2‖) ^ k) *
          ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x.1‖ *
            ‖iteratedFDeriv ℝ (n - i) g x.2‖) := by gcongr
      _ = (n.choose i : ℝ) * (((1 + ‖x.1‖) ^ k * ‖iteratedFDeriv ℝ i f x.1‖) *
          ((1 + ‖x.2‖) ^ k * ‖iteratedFDeriv ℝ (n - i) g x.2‖)) := by ring
      _ ≤ _ := by gcongr

@[simp] theorem externalProduct_apply (f : SchwartzMap E A) (g : SchwartzMap F A) (x : E × F) :
    f.externalProduct g x = f x.1 * g x.2 := rfl

end SchwartzMap

open ConstructiveQFT.OsterwalderSchraderAxiom

namespace NonzeroQFT

/-- Split a joint configuration into its first and second blocks. -/
def configSplit (d n m : ℕ) : Config d (n + m) ≃L[ℝ] Config d n × Config d m :=
  (ContinuousLinearEquiv.piCongrLeft (R := ℝ)
    (fun _ : Fin (n + m) => Point d) finSumFinEquiv).symm.trans
      (ContinuousLinearEquiv.sumPiEquivProdPi ℝ (Fin n) (Fin m) fun _ => Point d)

@[simp] theorem configSplit_fst_apply (d n m : ℕ) (x : Config d (n + m)) (i : Fin n) :
    (configSplit d n m x).1 i = x (Fin.castAdd m i) := rfl

@[simp] theorem configSplit_snd_apply (d n m : ℕ) (x : Config d (n + m)) (j : Fin m) :
    (configSplit d n m x).2 j = x (Fin.natAdd n j) := rfl

/-- Reflect the time coordinate at each insertion point. -/
def configReflection (d n : ℕ) : Config d n ≃L[ℝ] Config d n :=
  ContinuousLinearEquiv.piCongrRight fun _ : Fin n =>
    ContinuousLinearEquiv.piCongrRight fun i : Fin (d + 1) =>
      if i = 0 then ContinuousLinearEquiv.neg ℝ (M := ℝ)
      else ContinuousLinearEquiv.refl ℝ ℝ

@[simp] theorem configReflection_apply (d n : ℕ) (x : Config d n) :
    configReflection d n x = timeReflectionN d x := by
  funext i j
  by_cases hj : j = 0 <;> simp [configReflection, timeReflectionN, timeReflection, hj]

theorem iteratedFDeriv_comp_clm_eq_zero_of_flat
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} (hf : ContDiff ℝ ∞ f) (L : E →L[ℝ] F) {x : E} {k : ℕ}
    (hzero : iteratedFDeriv ℝ k f (L x) = 0) :
    iteratedFDeriv ℝ k (f ∘ L) x = 0 := by
  rw [L.iteratedFDeriv_comp_right hf x (by exact_mod_cast le_top), hzero]
  ext v
  rfl

theorem iteratedFDeriv_mul_eq_zero_of_flat
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {x : E} (k : ℕ)
    (hzero : (∀ j, iteratedFDeriv ℝ j f x = 0) ∨ (∀ j, iteratedFDeriv ℝ j g x = 0)) :
    iteratedFDeriv ℝ k (fun y => f y * g y) x = 0 := by
  apply norm_le_zero_iff.mp
  have h := norm_iteratedFDeriv_mul_le (n := k) hf hg x (by exact_mod_cast le_top)
  rcases hzero with hzero | hzero <;> simpa [hzero] using h

end NonzeroQFT
