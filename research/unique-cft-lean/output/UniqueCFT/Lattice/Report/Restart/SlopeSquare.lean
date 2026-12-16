module

public import UniqueCFT.Lattice.Report.Restart.Tame
public import UniqueCFT.Lattice.Report.Restart.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform mean-square bound on each actual letter under a
relative change of gain. The probe may be chosen after the constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open MeasureTheory Mixing QFTInfra.Foundation QFTModel.Ising3D Response Response.Block Filter Set
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n N : ℕ} {g : Fin N → RealTest} {B L α β : ℝ}

def LetterSlope (P : Protocol ν p) (n : ℕ) (L : ℝ) : Prop :=
  ∀ {s : ℕ} {W : Allowed P s} {Y Z : Allowed P (s*n)} {hn : 0 < n} {α β : ℝ},
    W.Follows Y hn (α*W.referenceGain n) → W.Follows Z hn (β*W.referenceGain n) →
    Y.slot = Z.slot → α ∈ Icc (1/2:ℝ) 2 → β ∈ Icc (1/2:ℝ) 2 →
    ∀ z b, (∫ σ, (delta Y Z z b σ)^2 ∂ν.val.toMeasure) ≤ (L*|α-β|)^2

theorem Slope.block_square (h : Slope P B g) (W : Allowed P s)
    (i : P.menu.I) (b : P.menu.A) (x : Table n P.menu.A)
    (ha : α ∈ Icc (1/2:ℝ) 2) (hb : β ∈ Icc (1/2:ℝ) 2) :
    (((P.menu.rule i).block n (α*W.referenceGain n) P.menu.mark x).mass b -
     ((P.menu.rule i).block n (β*W.referenceGain n) P.menu.mark x).mass b)^2 ≤
      B^2 * (2 * (1 + (N:ℝ) * ∑ j, (W.referenceGain n * U n (g j) P.menu.mark x)^2)) *
        |α-β|^2 := by
  let X := tableField n (W.referenceGain n) P.menu.mark x
  have he (t : ℝ) : (P.menu.rule i).sensor.read (t • X) =
      (P.menu.rule i).block n (t*W.referenceGain n) P.menu.mark x := by
    change (P.menu.rule i).law (fun j => t * X ((P.menu.rule i).test j)) = _
    simp only [X,tableField_apply,Formula.block,mul_assoc]
  have hh := h i b X α ha β hb
  rw [he,he] at hh
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans ?_
  rw [mul_pow,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hu := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => |X (g j)|)
  simp only [Finset.card_univ,Fintype.card_fin,sq_abs,X,tableField_apply] at hu
  have ht : (∑ j, |X (g j)|)^2 ≤
      (N:ℝ) * ∑ j, (W.referenceGain n * U n (g j) P.menu.mark x)^2 := by simpa only [X,tableField_apply] using hu
  linarith only [ht,sq_nonneg (1-∑ j, |X (g j)|)]

theorem Slope.point_square (h : Slope P B g) (W : Allowed P s)
    (n : ℕ) (i : P.menu.I) (b : P.menu.A) (σ : SpinConfiguration)
    (ha : α ∈ Icc (1/2:ℝ) 2) (hb : β ∈ Icc (1/2:ℝ) 2) :
    ((W.output n i (α*W.referenceGain n) σ).mass b -
     (W.output n i (β*W.referenceGain n) σ).mass b)^2 ≤
      B^2 * (2 * (1 + (N:ℝ) * ∑ j, power W n (g j) σ)) * |α-β|^2 := by
  rw [Allowed.output,Allowed.output,Formula.effective,Formula.effective,
    Law.bind_mass,Law.bind_mass,← Law.mean_sub,← sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) (Law.abs_mean_le _ _) 2).trans
  apply (mean_abs_sq _ _).trans
  refine (Law.mean_mono _ (fun x => h.block_square W i b x ha hb)).trans_eq ?_
  rw [Law.mean_mul_const,Law.mean_const_mul,Law.mean_const_mul,Law.mean_add,
    Law.mean_const,Law.mean_const_mul,
    Law.mean_sum _ _ (fun j x => (W.referenceGain n * U n (g j) P.menu.mark x)^2)]
  rfl

theorem uniform_letter_slope (ν : CriticalState) (p : NormalizationTest) (hB : 0 < B)
    (g : Fin N → RealTest)
    (hg : ∀ j, HasCompactSupport ⇑(g j) ∧ tsupport ⇑(g j) ⊆ Metric.ball 0 (1/2)) :
    ∃ L : ℝ, 0 < L ∧ ∀ P : Protocol ν p, Slope P B g →
      ∀ᶠ n : ℕ in atTop, LetterSlope P n L := by
  choose M hM hm using fun j => uniform_moment ν p (g j) (hg j)
  have hm' : 0 ≤ ∑ j, M j := Finset.sum_nonneg fun j _ => (hM j).le
  let K := B^2 * (2 * (1 + (N:ℝ) * ∑ j, M j))
  have hK : 0 < K := by unfold K; positivity
  refine ⟨Real.sqrt K,by positivity,?_⟩
  intro P h
  filter_upwards [eventually_all.mpr (fun j => hm j P)] with n h'
  intro s W Y Z hn α β hy hz hi ha hb z b
  rw [mul_pow,Real.sq_sqrt hK.le,← delta_shift]
  apply ((delta_local Y Z 0 b).square.integral_translate ν ((s*n) • z)).trans_le
  have hs := integrable_finsetSum Finset.univ
    (fun j _ => (power_local W n (g j)).integrable ν.val)
  refine le_trans (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (((((integrable_const (1:ℝ)).add (hs.const_mul (N:ℝ))).const_mul 2).const_mul
      (B^2)).mul_const (|α-β|^2)) (.of_forall ?_)) ?_
  · intro σ
    change (delta Y Z 0 b σ)^2 ≤ _
    rw [delta,follows_kernel hy,follows_kernel hz,hi]
    exact h.point_square W n Z.slot b σ ha hb
  rw [integral_mul_const,integral_const_mul,integral_const_mul,
    integral_add' (integrable_const _) (hs.const_mul (N:ℝ)),integral_const_mul,
    integral_finsetSum _ (fun j _ => (power_local W n (g j)).integrable ν.val),
    integral_const,probReal_univ,one_smul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h' j s W)
      (Nat.cast_nonneg N))) zero_le_two) (sq_nonneg _)) (sq_nonneg _)

end UniqueCFT.Report.Restart
end
