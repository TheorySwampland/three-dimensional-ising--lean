module

public import UniqueCFT.Lattice.SignedPivot.Cone
public import UniqueCFT.Lattice.SignedPivot.Difference
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-! Positive exponential tests determine all signed powers on their
local region. The finite differences use only sums and positive multiples
of nonnegative tests, and the majorant uses the actual exponential moment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.SignedPivot

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Coupling
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

open Set

variable {U : Set (Point 2)} {f g : RealTest} {w : TemperedField → ℝ}

theorem memLp_exp (hμ : IsSubsequentialScalingLimit ν p a μ) (hf : HasCompactSupport ⇑f) :
    MemLp (fun ω : TemperedField => Real.exp (ω f)) 2 μ.toMeasure :=
  (OrderedTest.memLp_exp_abs hμ hf).mono'
    (Real.continuous_exp.comp (continuous_eval_const f)).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (le_abs_self _))

lemma memLp_exp_pow (hμ : IsSubsequentialScalingLimit ν p a μ) (hf : Cone U f) (n : ℕ) :
    MemLp (fun ω : TemperedField => Real.exp |ω f| ^ n) 2 μ.toMeasure := by
  have ht := OrderedTest.memLp_exp_abs hμ (hf.smul (Nat.cast_nonneg n)).1
  simpa only [map_smul, smul_eq_mul, abs_mul, Nat.abs_cast, Real.exp_natCast_mul] using ht

def Annihilates (μ : FieldLaw) (U : Set (Point 2)) (w : TemperedField → ℝ) : Prop :=
  ∀ f : RealTest, Cone U f → (∫ ω, w ω * Real.exp (ω f) ∂μ.toMeasure) = 0

lemma Annihilates.finite (h : Annihilates μ U w) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hw : MemLp w 2 μ.toMeasure) (hf : Cone U f) (hg : Cone U g) (n : ℕ)
    {b : RealTest} (hb : Cone U b) :
    let F := fun ω => w ω * Real.exp (ω b) * (Real.exp (ω f) - Real.exp (ω g)) ^ n
    Integrable F μ.toMeasure ∧ (∫ ω, F ω ∂μ.toMeasure) = 0 := by
  induction n generalizing b with
  | zero =>
    simp only [pow_zero, mul_one]
    exact ⟨hw.integrable_mul (memLp_exp hμ hb.1), h b hb⟩
  | succ n ih =>
    obtain ⟨h₁,e₁⟩ := ih (hb.add hf)
    obtain ⟨h₂,e₂⟩ := ih (hb.add hg)
    let L (c : RealTest) (ω : TemperedField) :=
      w ω * Real.exp (ω c) * (Real.exp (ω f) - Real.exp (ω g)) ^ n
    have he (ω : TemperedField) :
        w ω * Real.exp (ω b) * (Real.exp (ω f) - Real.exp (ω g)) ^ (n+1) =
        L (b+f) ω - L (b+g) ω := by
      simp only [L, map_add, Real.exp_add, pow_succ]
      ring
    dsimp only
    simp_rw [he]
    exact ⟨h₁.sub h₂, (integral_sub h₁ h₂).trans (by rw [e₁,e₂,sub_zero])⟩

lemma Annihilates.difference (h : Annihilates μ U w)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hw : MemLp w 2 μ.toMeasure)
    (hf : Cone U f) (hg : Cone U g) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, w ω * SignedPivot.difference t (ω f) (ω g) ^ n ∂μ.toMeasure) = 0 := by
  have hh := (h.finite hμ hw (hf.smul ht) (hg.smul ht) n (Cone.zero U)).2
  simp only [map_zero, Real.exp_zero, mul_one, map_smul, smul_eq_mul] at hh
  simp only [SignedPivot.difference, div_pow, ← mul_div_assoc, integral_div, hh, zero_div]

theorem Annihilates.powers (h : Annihilates μ U w)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hw : MemLp w 2 μ.toMeasure)
    (ho : IsOpen U) (b : Cylinder.Test U) (n : ℕ) :
    (∫ ω, w ω * (ω b.val) ^ n ∂μ.toMeasure) = 0 := by
  obtain ⟨f,g,hf,hg,he⟩ := cone_difference ho b
  let B (ω : TemperedField) := |w ω| *
    (2^n * (Real.exp |ω f| ^ n + Real.exp |ω g| ^ n))
  have hi : Integrable B μ.toMeasure := hw.abs.integrable_mul
    (((memLp_exp_pow hμ hf n).add (memLp_exp_pow hμ hg n)).const_mul (2^n))
  let D (t : ℝ) (ω : TemperedField) := w ω * SignedPivot.difference t (ω f) (ω g) ^ n
  have hm (t : ℝ) : AEStronglyMeasurable (D t) μ.toMeasure := by
    have hc : Continuous (fun ω : TemperedField =>
        SignedPivot.difference t (ω f) (ω g) ^ n) := by
      unfold SignedPivot.difference
      fun_prop
    exact hw.aestronglyMeasurable.mul hc.aestronglyMeasurable
  have hu : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have hd := tendsto_integral_filter_of_dominated_convergence (μ := μ.toMeasure)
    (l := 𝓝[>] (0:ℝ)) (F := D) (f := fun ω => w ω * (ω b.val)^n) B
    (Eventually.of_forall hm)
    (by
      filter_upwards [self_mem_nhdsWithin, hu.eventually_le_const zero_lt_one] with t ht ht'
      refine ae_of_all _ fun ω => ?_
      dsimp only [D]
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (difference_bound ht ht' _ _ _) (abs_nonneg _))
    hi (ae_of_all _ fun ω => by
      rw [← he, map_sub]
      exact ((difference_tendsto (ω f) (ω g)).pow n).const_mul (w ω))
  refine tendsto_nhds_unique hd ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (h.difference hμ hw hf hg n (le_of_lt ht)).symm

end UniqueCFT.SignedPivot
end
