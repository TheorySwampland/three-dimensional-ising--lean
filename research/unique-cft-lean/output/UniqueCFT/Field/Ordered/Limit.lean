module

public import UniqueCFT.Field.Ordered.Gram
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Removal of coincident times by dominated convergence for the
positive joint measure. The convergence is in the full bulk L² norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.OrderedTest

open Set Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw} {n : ℕ}
    {ι : ℕ → Type*} [∀ j, Fintype (ι j)]

private theorem paired_compact {K : Set (Config 2 n)} (hK : IsCompact K) :
    IsCompact {x : Config 2 (n + n) | left x ∈ K ∧ right x ∈ K} := by
  let join : Config 2 n × Config 2 n → Config 2 (n + n) := fun x => Fin.append x.1 x.2
  have hc : Continuous join := by
    refine continuous_pi fun i => ?_
    induction i using Fin.addCases with
    | left i => simpa only [join, Fin.append_left, Function.comp_def] using
        ((continuous_apply i).comp (continuous_fst (Y := Config 2 n)))
    | right i => simpa only [join, Fin.append_right, Function.comp_def] using
        ((continuous_apply i).comp (continuous_snd (X := Config 2 n)))
  have he : {x : Config 2 (n + n) | left x ∈ K ∧ right x ∈ K} = join '' (K ×ˢ K) := by
    ext x
    constructor
    · intro hx
      refine ⟨(left x, right x), hx, ?_⟩
      funext i
      induction i using Fin.addCases with
      | left i => simp [join, left]
      | right i => simp only [join, Fin.append_right, right]
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      have hl : left (join (a,b)) = a := by funext i; simp only [left, join, Fin.append_left]
      have hr : right (join (a,b)) = b := by funext i; simp only [right, join, Fin.append_right]
      exact ⟨hl.symm ▸ ha, hr.symm ▸ hb⟩
  exact he.symm ▸ (hK.prod hK).image hc

theorem tendsto_combination_zero (hμ : IsSubsequentialScalingLimit ν p a μ)
    (f : ∀ j, ι j → Fin n → RealTest) (c : ∀ j, ι j → ℂ)
    (hf : ∀ j i k, HasCompactSupport (⇑(f j i k)))
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ j x, ‖coefficient (f j) (c j) x‖ ≤ C)
    {K : Set (Config 2 n)} (hK : IsCompact K)
    (hs : ∀ j x, x ∉ K → coefficient (f j) (c j) x = 0)
    (ht : ∀ x : Config 2 n, Function.Injective (fun i => x i 0) →
      Tendsto (fun j => coefficient (f j) (c j) x) atTop (𝓝 0)) :
    Tendsto (fun j => combination hμ (f j) (c j)) atTop (𝓝 0) := by
  obtain ⟨D⟩ := exists_joint hμ (n + n)
  let : D.law.Regular := D.regular
  let S := {x : Config 2 (n + n) | left x ∈ K ∧ right x ∈ K}
  let : IsFiniteMeasure (D.law.restrict S) :=
    isFiniteMeasure_restrict.mpr (paired_compact hK).measure_lt_top.ne
  let F (j : ℕ) (x : Config 2 (n + n)) :=
    conj (coefficient (f j) (c j) (left x)) * coefficient (f j) (c j) (right x)
  have hg (j : ℕ) := D.gram hμ (f j) (c j) (f j) (c j) (hf j) (hf j)
  have hlim : Tendsto (fun j => ∫ x in S, F j x ∂D.law) atTop (𝓝 0) := by
    have hu := tendsto_integral_of_dominated_convergence (μ := D.law.restrict S)
      (F := F) (f := fun _ => (0 : ℂ)) (fun _ => C ^ 2)
      (fun j => (hg j).1.restrict.aestronglyMeasurable) (integrable_const _)
    rw [integral_zero] at hu
    refine hu (fun j => ae_of_all _ fun x => ?_) ?_
    · unfold F
      rw [norm_mul, Complex.norm_conj, sq]
      exact mul_le_mul (hb j _) (hb j _) (norm_nonneg _) hc
    filter_upwards [ae_restrict_of_ae D.generic] with x hx
    have hl : Function.Injective (fun i => left x i 0) :=
      (hx 0).comp (Fin.castAdd_injective n n)
    have hr : Function.Injective (fun i => right x i 0) :=
      (hx 0).comp (Fin.natAdd_injective n n)
    simpa only [F, Complex.star_def, map_zero, zero_mul] using
      (ht _ hl).star.mul (ht _ hr)
  have hpair : Tendsto (fun j => ⟪combination hμ (f j) (c j),
      combination hμ (f j) (c j)⟫) atTop (𝓝 0) := by
    have h := hlim.const_mul D.factor
    rw [mul_zero] at h
    refine h.congr fun j => ?_
    rw [(hg j).2]
    apply congrArg (D.factor * ·)
    refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
    intro x hx
    by_cases hl : left x ∈ K
    · have hr : right x ∉ K := fun hr => hx ⟨hl, hr⟩
      unfold F
      rw [hs j _ hr, mul_zero]
    · unfold F
      rw [hs j _ hl, map_zero, zero_mul]
  have hsq := (Complex.continuous_re.tendsto _).comp hpair
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Function.comp_def, ← RCLike.re_to_complex, inner_self_eq_norm_sq,
    map_zero] at hsq
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

end UniqueCFT.OrderedTest
end
