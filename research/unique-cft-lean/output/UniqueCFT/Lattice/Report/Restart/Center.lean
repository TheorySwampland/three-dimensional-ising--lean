module

public import UniqueCFT.Lattice.Report.Restart.Curve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exchange a single centered private sign at quadratic cost in
the size of its input vector. The first-order terms cancel between
the change of the centering and the change of the sign probabilities. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open QFTModel.Ising3D
open scoped Classical

variable {I A : Type} [Fintype I] [Fintype A]
    {F : TemperedField → ℝ} {S : Finset RealTest} {C : ℝ}

theorem Curve.replace (hf : Curve F S C) (p q : Law A) (H : A → ℝ)
    (hH : ∀ a, |H a| = 1) (X Y : TemperedField) :
    |p.mean (fun a => F (X+(H a-p.mean H) • Y)) -
      q.mean (fun a => F (X+(H a-q.mean H) • Y))| ≤
      2*C*readSize S Y ^ 2 * |p.mean H-q.mean H| := by
  let m := p.mean H
  let n := q.mean H
  let f (t a : ℝ) := F (X+(a-t) • Y)
  have hm : |m| ≤ 1 := p.abs_mean_bound (fun a => (hH a).le)
  have hn : |n| ≤ 1 := q.abs_mean_bound (fun a => (hH a).le)
  have hi {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a-b| ≤ 2 :=
    (abs_sub a b).trans (by linarith)
  obtain ⟨d,hd⟩ := hf.affine X Y
  let g (a : A) := f m (H a) - f n (H a) - (n-m)*d
  have hu : |p.mean g| ≤ C * readSize S Y^2 * |m-n| := by
    apply p.abs_mean_bound
    intro a
    have h := hd (H a-m) (H a-n) (hi (hH a).le hm) (hi (hH a).le hn)
    rw [show H a - m - (H a - n) = n-m by ring,abs_sub_comm n m] at h
    exact h
  have hv : |(f n 1 - f n (-1))/2 - d| ≤ C * readSize S Y^2 := by
    have h := hd (1-n) (-1-n) (hi (by simp) hn) (hi (by simp) hn)
    rw [show 1 - n - (-1-n) = 2 by ring,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
    change |f n 1 - f n (-1) - 2*d| ≤ _ at h
    rw [show (f n 1 - f n (-1))/2 - d = (f n 1 - f n (-1) - 2*d)/2 by ring,
      abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
    exact h
  have hw : p.mean g = p.mean (fun a => f m (H a)) -
      p.mean (fun a => f n (H a)) - (n-m)*d := by
    unfold g
    rw [Law.mean_sub,Law.mean_sub,Law.mean_const]
  have he : p.mean (fun a => f m (H a)) - q.mean (fun a => f n (H a)) =
      p.mean g + ((f n 1 - f n (-1))/2 - d)*(m-n) := by
    rw [hw,binary_mean p hH (f n),binary_mean q hH (f n)]
    unfold n m
    ring
  change |p.mean (fun a => f m (H a)) - q.mean (fun a => f n (H a))| ≤ _
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact (add_le_add hu (mul_le_mul_of_nonneg_right hv (abs_nonneg _))).trans_eq
    (by unfold m n; ring)

def drift (p : I → Law A) (H : A → ℝ) (Y : I → TemperedField)
    (i : I) (x : I → A) := (H (x i) - (p i).mean H) • Y i

variable [DecidableEq I]

def center (p : I → Law A) (H : A → ℝ) (Y : I → TemperedField)
    (F : TemperedField → ℝ) (X : TemperedField) :=
  (Law.array p).mean (fun x => F (X + ∑ i, drift p H Y i x))

theorem Curve.exchange (hf : Curve F S C) (p q : I → Law A) (H : A → ℝ)
    (hH : ∀ a, |H a| = 1) (Y : I → TemperedField) (X : TemperedField) :
    |center p H Y F X - center q H Y F X| ≤
      ∑ i, 2*C*readSize S (Y i)^2 * |(p i).mean H-(q i).mean H| := by
  let P (T : Finset I) := fun j => if j ∈ T then p j else q j
  let f (T : Finset I) (x : I → A) := F (X + ∑ j, drift (P T) H Y j x)
  have h₁ : f Finset.univ = fun x => F (X + ∑ j, drift p H Y j x) := by simp [f,P]
  have h₂ : f ∅ = fun x => F (X + ∑ j, drift q H Y j x) := by simp [f,P]
  unfold center
  rw [← h₁,← h₂]
  apply Restart.exchange
  intro T i hi x
  let U := X + ∑ j ∈ Finset.univ.erase i, drift (P T) H Y j x
  have he (R : Finset I) (hr : ∀ j, j ≠ i → P R j = P T j) (a : A) :
      f R (Function.update x i a) = F (U + (H a - (P R i).mean H) • Y i) := by
    unfold f U
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),← add_assoc]
    have hg : ∑ j ∈ Finset.univ.erase i, drift (P R) H Y j (Function.update x i a) =
        ∑ j ∈ Finset.univ.erase i, drift (P T) H Y j x := by
      apply Finset.sum_congr rfl
      intro j hj
      have hn := (Finset.mem_erase.mp hj).1
      rw [drift,drift,Function.update_of_ne hn,hr j hn]
    rw [hg,drift,Function.update_self]
  have hin (j : I) (hj : j ≠ i) : P (insert i T) j = P T j := by simp [P,hj]
  simp only [he _ hin,he T (fun _ _ => rfl),show P (insert i T) i = p i by simp [P],
    show P T i = q i by simp [P,hi]]
  exact hf.replace (p i) (q i) H hH U (Y i)

end UniqueCFT.Report.Restart
end
