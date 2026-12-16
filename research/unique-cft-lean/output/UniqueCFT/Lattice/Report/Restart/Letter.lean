module

public import UniqueCFT.Lattice.Report.Restart.Measured
public import UniqueCFT.Lattice.Report.Speed.Rule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The entire next letter is a finite function of signs and of
the gain. Once the slots at this last step agree, forgetting the
single sign controls every possible output letter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open MeasureTheory Mixing QFTModel.Ising3D Response Response.Block Filter
open scoped Classical

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

theorem sign_exchange (p q : I → Law A) (H : A → ℝ) (hH : ∀ a, |H a| = 1)
    (G : (I → ℝ) → ℝ) (hg : ∀ x, |G x| ≤ 1) :
    |(Law.array p).mean (fun x => G (H ∘ x)) - (Law.array q).mean (fun x => G (H ∘ x))| ≤
      ∑ i, |(p i).mean H - (q i).mean H| := by
  apply exchange p q (fun _ x => G (H ∘ x))
  intro _ i _ x
  let g (t : ℝ) := G (Function.update (H ∘ x) i t)
  have he (a : A) : G (H ∘ Function.update x i a) = g (H a) := by
    apply congrArg G
    funext j
    by_cases h : j = i <;> simp [h]
  simp_rw [he]
  rw [binary_mean _ hH g,binary_mean _ hH g,add_sub_add_left_eq_sub,← sub_mul,abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
  exact (abs_sub _ _).trans ((add_le_add (hg _) (hg _)).trans_eq (by norm_num))

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {t u D B : ℝ} {W V : Allowed P s} {Y Z : Allowed P (s*n)}
    {hn : 0 < n}

def cost (P : Protocol ν p) := ∑ i, (P.menu.rule i).gainCost

theorem cost_nonneg (P : Protocol ν p) : 0 ≤ cost P :=
  Finset.sum_nonneg fun i _ => (P.menu.rule i).gainCost_nonneg P.menu.pos

set_option maxHeartbeats 800000 in
theorem output_letter (hn : 0 < n) (W V : Allowed P s) (i : P.menu.I)
    (t u : ℝ) (b : P.menu.A) (σ : SpinConfiguration) :
    |(W.output n i t σ).mass b - (V.output n i u σ).mass b| ≤
      cost P * |t-u| + ∑ j, |gap W V n σ j| := by
  let F := P.menu.rule i
  let H := P.menu.mark
  let G (x : Index n → ℝ) := (F.law (fun j => u * U n (F.test j) id x)).mass b
  have hG (x) : |G x| ≤ 1 := by
    unfold G
    rw [abs_of_pos (Law.positive _ _)]
    exact Law.le_one _ _
  apply (abs_sub_le _ ((W.output n i u σ).mass b) _).trans
  refine add_le_add ?_ (sign_exchange (laws W n σ) (laws V n σ) H P.menu.unit G hG)
  change |(Law.array (laws W n σ)).mean (fun x => (F.block n t H x).mass b) -
    (Law.array (laws W n σ)).mean (fun x => (F.block n u H x).mass b)| ≤ _
  rw [← Law.mean_sub]
  apply Law.abs_mean_bound
  intro x
  have hs := Speed.dist_of_log (Law.positive _ _) (Law.positive _ _)
    (Law.le_one _ _) (Law.le_one _ _) (F.log_block_gain_dist P.menu.pos hn
      (fun a => (P.menu.unit a).le) x b t u)
  rw [one_mul,Real.dist_eq,Real.dist_eq] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum
    (f := fun j => (P.menu.rule j).gainCost)
    (fun j _ => (P.menu.rule j).gainCost_nonneg P.menu.pos) (Finset.mem_univ i)) (abs_nonneg _))

def LetterClose (W V : Allowed P s) (D : ℝ) : Prop :=
  ∀ (z : Site) (b : P.menu.A),
    (∫ σ, |((W.copies z).kernel σ).mass b - ((V.copies z).kernel σ).mass b| ∂ν.val.toMeasure) ≤ D

theorem Close.letter (h : Close W V D) (hd : 0 < D)
    (hy : W.Follows Y hn t) (hz : V.Follows Z hn u) (hi : Y.slot = Z.slot)
    (hg : |t-u| ≤ B*D) : LetterClose Y Z ((cost P * B + (n:ℝ)^3)*D) := by
  intro z b
  let U (σ : SpinConfiguration) :=
    |((Y.copies 0).kernel σ).mass b - ((Z.copies 0).kernel σ).mass b|
  have hl : SpinLocal ((Y.copies 0).sites ∪ (Z.copies 0).sites) U := by
    intro σ τ he
    exact congrArg abs (congrArg₂ (· - ·)
      (((Y.copies 0).locality b).mono Finset.subset_union_left σ τ he)
      (((Z.copies 0).locality b).mono Finset.subset_union_right σ τ he))
  have h₁ : Integrable (fun _ => cost P * |t-u|) ν.val.toMeasure := integrable_const _
  have h₂ : Integrable (fun σ => ∑ j, |gap W V n σ j|) ν.val.toMeasure :=
    integrable_finsetSum _ (fun j _ => (gap_local W V n j).abs.integrable ν.val)
  have h₃ (σ : SpinConfiguration) : U σ ≤ cost P * |t-u| + ∑ j, |gap W V n σ j| := by
    unfold U
    rw [follows_kernel hy,follows_kernel hz,hi]
    exact output_letter hn W V Z.slot t u b σ
  have he : shiftReading ((s*n) • z) U = fun σ =>
      |((Y.copies z).kernel σ).mass b - ((Z.copies z).kernel σ).mass b| := by
    funext σ
    simp only [shiftReading,U,Allowed.copies,Instrument.copies,Instrument.move,smul_zero,add_zero]
  rw [← he]
  apply (hl.integral_translate ν ((s*n) • z)).trans_le
  apply (integral_mono (hl.integrable _) (h₁.add h₂) h₃).trans
  rw [integral_add' h₁ h₂,integral_const,probReal_univ,one_smul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hg (cost_nonneg P))
    (h.total_abs hd n)).trans_eq (by ring)

end UniqueCFT.Report.Restart
end
