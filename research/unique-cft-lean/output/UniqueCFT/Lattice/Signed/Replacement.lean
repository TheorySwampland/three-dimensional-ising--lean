module

public import UniqueCFT.Lattice.Signed.Cost
public import UniqueCFT.Lattice.Signed.Sinh

/-!
# Stability under the two magnetic replacements

An approximation in absolute first moment does not incur a fixed
covariance error. The error retains a full magnetic amplitude because
its entire support still lies to one side of the middle separator.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.SignedPivot

open Mixing MeasureTheory Filter IsingI.BoxHit
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable {ν : CriticalState} {n m : ℕ} {δ C d : ℝ}
  {F G H J A B X Y : SpinConfiguration → ℝ}

structure Near (ν : CriticalState) (n : ℕ) (δ : ℝ) (F A : SpinConfiguration → ℝ) : Prop where
  original : SpinLocal (inner n) F
  bounded : ∀ σ, |F σ| ≤ 1
  magnetic : SpinLocal (outer n) A
  error : spinL1 ν (fun σ =>
    recordPrediction ν.val (inner n) (outer n) (oddPart F) σ - A σ) ≤ δ

structure Far (ν : CriticalState) (m : ℕ) (δ : ℝ) (H B : SpinConfiguration → ℝ) : Prop where
  original : SpinLocal (outer m) H
  bounded : ∀ σ, |H σ| ≤ 1
  magnetic : SpinLocal (far m) B
  error : spinL1 ν (fun σ =>
    recordPrediction ν.val (outer m) (inner m) (oddPart H) σ - B σ) ≤ δ

theorem Near.mass (h : Near ν n δ F A) (hδ : δ ≤ 1) : spinL1 ν A ≤ 2 := by
  have hl := spinL1_sub_bound ν
    (recordPrediction_local ν.val (inner n) (outer n) (oddPart F)) h.magnetic
  have hp : spinL1 ν (recordPrediction ν.val (inner n) (outer n) (oddPart F)) ≤ 1 :=
    (recordPrediction_abs ν _ h.original.oddPart).trans
      (spinL1_le_one ν h.original.oddPart (oddPart_bounded h.bounded))
  exact hl.trans ((add_le_add hp (h.error.trans hδ)).trans_eq (by norm_num))

theorem Far.mass (h : Far ν m δ H B) (hδ : δ ≤ 1) : spinL1 ν B ≤ 2 := by
  have hl := spinL1_sub_bound ν
    (recordPrediction_local ν.val (outer m) (inner m) (oddPart H)) h.magnetic
  have hp : spinL1 ν (recordPrediction ν.val (outer m) (inner m) (oddPart H)) ≤ 1 :=
    (recordPrediction_abs ν _ h.original.oddPart).trans
      (spinL1_le_one ν h.original.oddPart (oddPart_bounded h.bounded))
  exact hl.trans ((add_le_add hp (h.error.trans hδ)).trans_eq (by norm_num))

private theorem cost_mono {r s t : ℝ} (hr : 0 ≤ r) (hu : spinL1 ν F ≤ s)
    (hv : spinL1 ν H ≤ t) : r * spinL1 ν F * spinL1 ν H ≤ r * s * t :=
  mul_le_mul (mul_le_mul_of_nonneg_left hu hr) hv (spinL1_nonneg _ _)
    (mul_nonneg hr ((spinL1_nonneg _ _).trans hu))

theorem ShellMix.replace_pair (h : ShellMix ν n m C d) (hd : d ≤ δ) (hδ : δ ≤ 1)
    (hf : Near ν n δ F A) (hh : Far ν m δ H B) :
    |spinCov ν F H - spinCov ν A B| ≤ 4*C*δ*d ∧
    |spinCov ν F H| ≤ 4*C*d ∧ |spinCov ν A B| ≤ 4*C*d := by
  have hc := h.constant
  have hp := h.positive
  have hu := spinL1_le_one ν hf.original hf.bounded
  have hv := spinL1_le_one ν hh.original hh.bounded
  have la := hf.magnetic.mono (outer_near n)
  have lf := hf.original.mono (inner_near n)
  have lh := hh.original.mono (outer_far m)
  have hpair := (h.ordinary lf lh).trans (cost_mono (by positivity) hu hv)
  have hrep := (h.ordinary la hh.magnetic).trans
    (cost_mono (by positivity) (hf.mass hδ) (hh.mass hδ))
  refine ⟨?_,by linarith only [hpair, mul_pos hc hp],hrep.trans_eq (by ring)⟩
  have he : spinL1 ν (evenPart F) ≤ 1 :=
    (hf.original.integral_abs_evenPart ν).trans hu
  have hz := (h.even lf.evenPart lh (evenPart_even F)).trans
    (cost_mono (by positivity) he hv)
  rw [← spinCov_oddParts ν lf lh,predict_pair ν h.near h.room
    hf.original.oddPart hh.original.oddPart |>.symm] at hz
  let U := recordPrediction ν.val (inner n) (outer n) (oddPart F)
  let V := recordPrediction ν.val (outer m) (inner m) (oddPart H)
  have lu : SpinLocal (box (3*n)) U :=
    (recordPrediction_local _ _ _ _).mono (outer_near n)
  have lv : SpinLocal (far m) V := predict_far_local ν hh.original.oddPart
  have hv' : spinL1 ν V ≤ 1 := (recordPrediction_abs ν _ hh.original.oddPart).trans
    (spinL1_le_one ν hh.original.oddPart (oddPart_bounded hh.bounded))
  have h₁ := (h.ordinary (lu.sub la) lv).trans (cost_mono (by positivity) hf.error hv')
  have h₂ := (h.ordinary la (lv.sub hh.magnetic)).trans
    (cost_mono (by positivity) (hf.mass hδ) hh.error)
  rw [spinCov_sub_left ν lu la lv] at h₁
  rw [spinCov_sub_right ν la lv hh.magnetic] at h₂
  change |spinCov ν F H - spinCov ν U V| ≤ _ at hz
  refine (abs_sub_le _ (spinCov ν U V) _).trans ?_
  have h₃ := (abs_sub_le _ (spinCov ν A V) _).trans (add_le_add h₁ h₂)
  exact (add_le_add hz h₃).trans (by
    linarith only [mul_le_mul_of_nonneg_left hd (mul_pos hc hp).le])

private theorem product_error {a b c e M E : ℝ}
    (ha : |a-c| ≤ E) (hb : |b-e| ≤ E) (hc : |c| ≤ M) (hd : |b| ≤ M) :
    |a*b-c*e| ≤ 2*E*M := by
  rw [show a*b-c*e = (a-c)*b+(b-e)*c by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hp := (abs_nonneg _).trans ha
  exact (add_le_add (mul_le_mul ha hd (abs_nonneg _) hp)
    (mul_le_mul hb hc (abs_nonneg _) hp)).trans_eq (by ring)

/-- Loss in a two-by-two determinant from the four first-moment errors. -/
theorem ShellMix.replace_det (h : ShellMix ν n m C d) (hd : d ≤ δ) (hδ : δ ≤ 1)
    (hf : Near ν n δ F A) (hg : Near ν n δ G X)
    (hh : Far ν m δ H B) (hj : Far ν m δ J Y) :
    |spinDet ν F G H J| ≤ |spinDet ν A X B Y| + 64*C^2*δ*d^2 := by
  obtain ⟨e₁,_,a₁⟩ := h.replace_pair hd hδ hf hh
  obtain ⟨e₂,a₂,_⟩ := h.replace_pair hd hδ hg hj
  obtain ⟨e₃,_,a₃⟩ := h.replace_pair hd hδ hf hj
  obtain ⟨e₄,a₄,_⟩ := h.replace_pair hd hδ hg hh
  have h₁ := product_error e₁ e₂ a₁ a₂
  have h₂ := product_error e₃ e₄ a₃ a₄
  have h₃ := (abs_sub _ _).trans (add_le_add h₁ h₂)
  change |spinCov ν F H * spinCov ν G J - spinCov ν F J * spinCov ν G H| ≤
    |spinCov ν A B * spinCov ν X Y - spinCov ν A Y * spinCov ν X B| + 64*C^2*δ*d^2
  rw [show spinCov ν F H * spinCov ν G J - spinCov ν F J * spinCov ν G H =
    (spinCov ν A B * spinCov ν X Y - spinCov ν A Y * spinCov ν X B) +
    ((spinCov ν F H * spinCov ν G J - spinCov ν A B * spinCov ν X Y) -
      (spinCov ν F J * spinCov ν G H - spinCov ν A Y * spinCov ν X B)) by ring]
  exact (abs_add_le _ _).trans (add_le_add_right (h₃.trans_eq (by ring)) _)

end UniqueCFT.SignedPivot
end
