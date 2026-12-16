module

public import UniqueCFT.Lattice.Report.Restart.Even
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite set of magnetic probes controls the first variation and
a uniform quadratic remainder along lines. In the latter estimate
the length of the secant is retained even for very close endpoints. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open QFTModel.Ising3D
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest}
    {A : Type} [Fintype A] {F G : TemperedField → ℝ}
    {S T : Finset RealTest} {C D : ℝ}

def readSize (S : Finset RealTest) (X : TemperedField) : ℝ := ∑ f ∈ S, |X f|

theorem readSize_nonneg (S : Finset RealTest) (X : TemperedField) :
    0 ≤ readSize S X := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem readSize_mono (X : TemperedField) (h : S ⊆ T) :
    readSize S X ≤ readSize T X :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => abs_nonneg _

theorem le_readSize (X : TemperedField) {f : RealTest} (h : f ∈ S) :
    |X f| ≤ readSize S X := Finset.single_le_sum (f := fun g => |X g|) (fun _ _ => abs_nonneg _) h

theorem readSize_smul (S : Finset RealTest) (X : TemperedField) (t : ℝ) :
    readSize S (t • X) = |t| * readSize S X := by
  simp only [readSize,smul_apply,smul_eq_mul,abs_mul,Finset.mul_sum]

structure Curve (F : TemperedField → ℝ) (S : Finset RealTest) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  change : ∀ X Y, |F X - F Y| ≤ C * readSize S (X-Y)
  affine : ∀ X Y, ∃ d : ℝ, ∀ s t : ℝ, |s| ≤ 2 → |t| ≤ 2 →
    |F (X+s • Y) - F (X+t • Y) - (s-t)*d| ≤ C * readSize S Y ^ 2 * |s-t|

def TameSensor (H : Sensor A) : Prop :=
  ∀ a : A, ∃ (S : Finset RealTest) (C : ℝ), Curve (fun X => (H.read X).mass a) S C

def Tame (P : Protocol ν p) : Prop := ∀ i, TameSensor (P.menu.rule i).sensor

namespace Curve

theorem line (h : Curve F S C) (X Y : TemperedField) (s t : ℝ) :
    |F (X+s • Y) - F (X+t • Y)| ≤ C * readSize S Y * |s-t| := by
  apply (h.change _ _).trans_eq
  rw [add_sub_add_left_eq_sub,← sub_smul s t Y,readSize_smul]
  ring

theorem mono (h : Curve F S C) (hs : S ⊆ T) (hc : C ≤ D) : Curve F T D := by
  refine ⟨h.nonneg.trans hc,fun X Y => (h.change X Y).trans
    (mul_le_mul hc (readSize_mono _ hs) (readSize_nonneg _ _) (h.nonneg.trans hc)),?_⟩
  intro X Y
  obtain ⟨d,hd⟩ := h.affine X Y
  exact ⟨d,fun s t hs' ht => (hd s t hs' ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hc (pow_le_pow_left₀ (readSize_nonneg _ _) (readSize_mono _ hs) 2)
      (sq_nonneg _) (h.nonneg.trans hc)) (abs_nonneg _))⟩

theorem affine_map (h : Curve F S C) (a b : ℝ) :
    Curve (fun X => b + a * F X) S (|a| * C) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.nonneg,?_,?_⟩
  · intro X Y
    rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.change _ _) (abs_nonneg _)
  intro X Y
  obtain ⟨d,hd⟩ := h.affine X Y
  refine ⟨a*d,fun s t hs ht => ?_⟩
  rw [add_sub_add_left_eq_sub,← mul_sub,mul_left_comm (s-t),← mul_sub,abs_mul,
    mul_assoc |a| C,mul_assoc |a|]
  exact mul_le_mul_of_nonneg_left (hd s t hs ht) (abs_nonneg _)

private theorem line_bound (h : Curve F S C) (X Y : TemperedField) {s : ℝ} (hs : |s| ≤ 2) :
    |F (X + s • Y) - F X| ≤ C * readSize S Y * 2 := by
  have hu := h.line X Y s 0
  rw [zero_smul,add_zero,sub_zero] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left hs (mul_nonneg h.nonneg (readSize_nonneg _ _)))

theorem mul (hf : Curve F S C) (hg : Curve G S D) (hF : ∀ X, |F X| ≤ 1) (hG : ∀ X, |G X| ≤ 1) :
    Curve (fun X => F X * G X) S (C + D + 4*C*D) := by
  have hc := hf.nonneg
  have hd := hg.nonneg
  refine ⟨by positivity,?_,?_⟩
  · intro X Y
    apply (abs_sub_le _ (F Y * G X) _).trans
    rw [← sub_mul,← mul_sub,abs_mul,abs_mul]
    apply (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hG X)).trans (hf.change X Y))
      ((mul_le_of_le_one_left (abs_nonneg _) (hF Y)).trans (hg.change X Y))).trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (readSize_nonneg _ _)
  intro X Y
  obtain ⟨d,hd'⟩ := hf.affine X Y
  obtain ⟨e,he'⟩ := hg.affine X Y
  refine ⟨d*G X+F X*e,fun s t hs ht => ?_⟩
  let U := X + s • Y
  let V := X + t • Y
  have hx : F U*G U - F V*G V - (s-t)*(d*G X+F X*e) =
      (F U-F V-(s-t)*d)*G X + F X*(G U-G V-(s-t)*e) +
        ((F U-F X)*(G U-G V)+(F U-F V)*(G V-G X)) := by ring
  rw [hx]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans
  simp only [abs_mul]
  apply (add_le_add (add_le_add
    ((mul_le_of_le_one_right (abs_nonneg _) (hG X)).trans (hd' s t hs ht))
    ((mul_le_of_le_one_left (abs_nonneg _) (hF X)).trans (he' s t hs ht)))
    (add_le_add (mul_le_mul (hf.line_bound X Y hs) (hg.line X Y s t)
      (abs_nonneg _) (mul_nonneg (mul_nonneg hc (readSize_nonneg _ _)) zero_le_two))
      (mul_le_mul (hf.line X Y s t) (hg.line_bound X Y ht) (abs_nonneg _)
        (mul_nonneg (mul_nonneg hc (readSize_nonneg _ _)) (abs_nonneg _))))).trans_eq
  ring

end Curve

theorem TameSensor.together {B : Type} [Fintype B] {H : Sensor A} {J : Sensor B}
    (hH : TameSensor H) (hJ : TameSensor J) : TameSensor (H.together J) := by
  rintro ⟨a,b⟩
  obtain ⟨S,C,h⟩ := hH a
  obtain ⟨T,D,k⟩ := hJ b
  exact ⟨S ∪ T,_,(h.mono Finset.subset_union_left le_rfl).mul
    (k.mono Finset.subset_union_right le_rfl)
    (fun X => (abs_of_pos ((H.read X).positive a)).trans_le ((H.read X).le_one _))
    (fun X => (abs_of_pos ((J.read X).positive b)).trans_le ((J.read X).le_one _))⟩

end UniqueCFT.Report.Restart
end
