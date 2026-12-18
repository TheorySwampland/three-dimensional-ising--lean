module

public import StressTensor.Ward.Shift
public import StressTensor.Local.Integral
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Noise-only Wick ordering at arbitrary magnetic order. A Wick readout
recovers the unmodified product under a translated standard Gaussian.
Its first noise coefficient is the full directional derivative of that
product. The inductive construction subtracts only instrumental pairings. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open Filter MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A single continuous readout valid for every deterministic signal. -/
structure Wick (q : ι → E) (J : Finset ι) (F : E → ℝ) : Prop where
  cont : Continuous F
  moments : ∀ (s : E) (p : ℝ≥0∞), p ≠ ∞ →
    MemLp (fun y => F (y + s)) p (stdGaussian E)
  recover : ∀ s : E, (∫ y, F (y + s) ∂stdGaussian E) = ∏ i ∈ J, ⟪q i, s⟫

variable {q : ι → E} {J : Finset ι} {F : E → ℝ}

omit [BorelSpace E] in
theorem Wick.l2 (h : Wick q J F) (s : E) :
    MemLp (fun y => F (y + s)) 2 (stdGaussian E) :=
  h.moments s 2 (by simp)

omit [BorelSpace E] in
theorem Wick.integrable (h : Wick q J F) (s : E) :
    Integrable (fun y => F (y + s)) (stdGaussian E) :=
  (h.l2 s).integrable (by norm_num)

omit [BorelSpace E] in
theorem Wick.empty (q : ι → E) : Wick q ∅ (fun _ => 1) :=
  ⟨continuous_const, fun _ _ _ => memLp_const _, fun _ => by simp⟩

variable [DecidableEq ι]

/-- One insertion changes at a time, retaining all other factors.
It also covers zero signals and repeated or vanishing polarizations. -/
theorem Wick.first (h : Wick q J F) (s v : E) :
    (∫ y, ⟪v, y⟫ * F (y + s) ∂stdGaussian E) =
      ∑ i ∈ J, ⟪q i, v⟫ * ∏ j ∈ J.erase i, ⟪q j, s⟫ := by
  have ht := derivative_at_signal s v h.cont (h.l2 s)
  simp_rw [h.recover] at ht
  have hd (i : ι) : HasDerivAt (fun t : ℝ => ⟪q i, s + t • v⟫) ⟪q i, v⟫ 0 := by
    simp only [inner_add_right, real_inner_smul_right]
    simpa only [one_mul] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const ⟪q i, v⟫).const_add ⟪q i, s⟫
  apply ht.unique
  simpa only [zero_smul, add_zero, smul_eq_mul, mul_comm] using
    HasDerivAt.fun_finsetProd (u := J) (fun i _ => hd i)

private theorem twice_holder (p : ℝ≥0∞) : ENNReal.HolderTriple (2*p) (2*p) p := by
  constructor
  rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)), ← two_mul,
    ENNReal.mul_inv_cancel_left (by norm_num) (by simp)]

private theorem shifted_linear_lp (u s : E) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun y => ⟪u, y + s⟫) p (stdGaussian E) := by
  simp only [inner_add_right]
  exact (IsGaussian.memLp_dual (stdGaussian E) (innerSL ℝ u) p hp).add (memLp_const _)

/-- Add one magnetic leg. Each contraction removes that leg and exactly
one other label from the remaining Wick product. -/
theorem Wick.insert {i : ι} (hi : i ∉ J) (h : Wick q J F) {G : ι → E → ℝ}
    (hG : ∀ j, Wick q (J.erase j) (G j)) :
    Wick q (insert i J) (fun x => ⟪q i, x⟫ * F x - ∑ j ∈ J, ⟪q j, q i⟫ * G j x) := by
  refine ⟨(continuous_const.inner continuous_id |>.mul h.cont).sub
    (continuous_finsetSum _ fun j _ => continuous_const.mul (hG j).cont), ?_, ?_⟩
  · intro s p hp
    let _ := twice_holder p
    have h2p : 2 * p ≠ ∞ := ENNReal.mul_ne_top (by simp) hp
    exact ((shifted_linear_lp (q i) s _ h2p).fun_mul (h.moments s _ h2p)).sub
      (memLp_finsetSum _ (fun j _ => ((hG j).moments s p hp).const_mul _))
  · intro s
    have hi₁ : Integrable (fun y => ⟪q i, y⟫ * F (y + s)) (stdGaussian E) :=
      (IsGaussian.memLp_dual (stdGaussian E) (innerSL ℝ (q i)) 2 (by simp)).integrable_mul (h.l2 s)
    have hi₂ : Integrable (fun y => ⟪q i, s⟫ * F (y + s)) (stdGaussian E) :=
      (h.integrable s).const_mul _
    have hg (j : ι) (_ : j ∈ J) : Integrable (fun y => ⟪q j, q i⟫ * G j (y + s))
        (stdGaussian E) := ((hG j).integrable s).const_mul _
    simp only [inner_add_right, add_mul]
    rw [integral_sub _ (integrable_finsetSum J hg), integral_add hi₁ hi₂,
      integral_finsetSum J hg, integral_const_mul, h.recover, h.first, Finset.prod_insert hi]
    · simp_rw [integral_const_mul, fun j => (hG j).recover]
      ring
    · exact hi₁.add hi₂

theorem exists_wick (q : ι → E) (J : Finset ι) : ∃ F, Wick q J F := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with h | h
    · subst J
      exact ⟨_, Wick.empty q⟩
    obtain ⟨i, hi⟩ := h
    have hs := Finset.erase_ssubset hi
    obtain ⟨F, hF⟩ := ih _ hs
    choose G hG using fun j => ih ((J.erase i).erase j)
      (Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset _ _) hs)
    rw [← Finset.insert_erase hi]
    exact ⟨_, Wick.insert (Finset.notMem_erase _ _) hF hG⟩

variable {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (S V : Ω → E)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
include hp h1

omit [DecidableEq ι] in
theorem Wick.mixture (h : Wick q J F) :
    (∫ y, F y ∂Local.reportLaw p S) = ∑ ω, p ω * ∏ i ∈ J, ⟪q i, S ω⟫ := by
  rw [Local.integral_report p S hp h1 F h.cont.measurable (fun i => h.integrable _)]
  simp_rw [h.recover]

/-- Exact fixed-data score insertion. No approximation in the noise level,
observation dimension or order of the polynomial is involved. -/
theorem Wick.score (h : Wick q J F) :
    (∫ y, Local.score p S V y * F y ∂Local.reportLaw p S) =
      ∑ ω, p ω * ∑ i ∈ J, ⟪q i, V ω⟫ * ∏ j ∈ J.erase i, ⟪q j, S ω⟫ := by
  rw [Local.integral_score_mul p S V hp h1 F h.cont.measurable (fun i => h.l2 _)]
  simp_rw [h.first]

end StressTensor.Ward
end
