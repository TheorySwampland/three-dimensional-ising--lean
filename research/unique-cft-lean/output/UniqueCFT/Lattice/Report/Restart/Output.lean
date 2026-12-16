module

public import UniqueCFT.Lattice.Report.Restart.Moment
import Mathlib.Tactic.Positivity

/-! The true block kernel is uniformly Lipschitz in relative gain
even when the auxiliary calibration probe varies. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open MeasureTheory Mixing QFTModel.Ising3D Response Response.Block Filter Set
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n N : ℕ} {g : Fin N → RealTest} {B L α β : ℝ} {W : Allowed P s}

def OutputSlope (P : Protocol ν p) (n : ℕ) (L : ℝ) : Prop :=
  ∀ s, ∀ W : Allowed P s, ∀ i b, ∀ α ∈ Icc (1/2:ℝ) 2, ∀ β ∈ Icc (1/2:ℝ) 2,
    (∫ σ, |(W.output n i (α*W.referenceGain n) σ).mass b -
      (W.output n i (β*W.referenceGain n) σ).mass b| ∂ν.val.toMeasure) ≤ L * |α-β|

theorem uniform_output (ν : CriticalState) (p : NormalizationTest) (hB : 0 < B)
    (g : Fin N → RealTest)
    (hg : ∀ j, HasCompactSupport ⇑(g j) ∧ tsupport ⇑(g j) ⊆ Metric.ball 0 (1/2)) :
    ∃ L : ℝ, 0 < L ∧ ∀ P : Protocol ν p, Slope P B g →
      ∀ᶠ n : ℕ in atTop, OutputSlope P n L := by
  choose M hM hm using fun j => uniform_moment ν p (g j) (hg j)
  have hn : 0 ≤ ∑ j, (1+M j) := Finset.sum_nonneg fun j _ =>
    add_nonneg zero_le_one (hM j).le
  refine ⟨B*(1+∑ j, (1+M j)),by positivity,?_⟩
  intro P h
  filter_upwards [eventually_all.mpr (fun j => hm j P)] with n h' s W i b α ha β hb
  have hi (j : Fin N) : Integrable (fun σ => 1 + power W n (g j) σ) ν.val.toMeasure :=
    (integrable_const _).add ((power_local W n (g j)).integrable _)
  have hs := integrable_finsetSum Finset.univ (fun j _ => hi j)
  refine le_trans (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    ((((integrable_const (1:ℝ)).add hs).const_mul B).mul_const |α-β|)
    (.of_forall fun σ => h.point hB.le W n i b σ ha hb)) ?_
  rw [integral_mul_const,integral_const_mul,integral_add' (integrable_const _) hs,
    integral_finsetSum _ (fun j _ => hi j),integral_const,probReal_univ,one_smul]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (Finset.sum_le_sum ?_)) hB.le) (abs_nonneg _)
  intro j _
  rw [integral_add (integrable_const _) ((power_local W n (g j)).integrable _),
    integral_const,probReal_univ,one_smul]
  exact add_le_add le_rfl (h' j s W)

set_option maxHeartbeats 500000 in
theorem OutputSlope.letter (h : OutputSlope P n L) {Y Z : Allowed P (s*n)} {hn : 0 < n}
    (ha : α ∈ Icc (1/2:ℝ) 2) (hb : β ∈ Icc (1/2:ℝ) 2)
    (hy : W.Follows Y hn (α*W.referenceGain n)) (hz : W.Follows Z hn (β*W.referenceGain n))
    (hi : Y.slot = Z.slot) : LetterClose Y Z (L*|α-β|) := by
  intro z b
  let U (σ : SpinConfiguration) :=
    |((Y.copies 0).kernel σ).mass b - ((Z.copies 0).kernel σ).mass b|
  have hl : SpinLocal ((Y.copies 0).sites ∪ (Z.copies 0).sites) U := by
    intro σ τ he
    exact congrArg abs (congrArg₂ (· - ·)
      (((Y.copies 0).locality b).mono Finset.subset_union_left σ τ he)
      (((Z.copies 0).locality b).mono Finset.subset_union_right σ τ he))
  have he : shiftReading ((s*n) • z) U = fun σ =>
      |((Y.copies z).kernel σ).mass b - ((Z.copies z).kernel σ).mass b| := by
    funext σ
    simp only [shiftReading,U,Allowed.copies,Instrument.copies,Instrument.move,smul_zero,add_zero]
  rw [← he]
  apply (hl.integral_translate ν ((s*n) • z)).trans_le
  have hm : U = fun σ => |(W.output n Z.slot (α*W.referenceGain n) σ).mass b -
      (W.output n Z.slot (β*W.referenceGain n) σ).mass b| := by
    funext σ
    unfold U
    rw [follows_kernel hy,follows_kernel hz,hi]
    rfl
  rw [hm]
  exact h s W Z.slot b α ha β hb

end UniqueCFT.Report.Restart
end
