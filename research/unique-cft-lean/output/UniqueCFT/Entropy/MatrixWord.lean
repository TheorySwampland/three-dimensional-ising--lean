module

public import UniqueCFT.Entropy.MatrixPinch
public import UniqueCFT.Entropy.Kosaki.Transfer

/-! Strong approximation is stable under finite real matrix words.
The same operations preserve every measured register. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open Filter
open scoped Topology

namespace Kosaki

variable {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : ∀ n, E →L[ℝ] H n} {X Y : ∀ n, H n →L[ℝ] H n} {x y : E →L[ℝ] E}

theorem StrongAction.comp {S : (∀ n, H n) → E → Prop}
    (hx : StrongAction S X x) (hy : StrongAction S Y y) :
    StrongAction S (fun n => (X n).comp (Y n)) (x.comp y) := by
  obtain ⟨M, hM⟩ := hx.bounded
  obtain ⟨N, hN⟩ := hy.bounded
  refine ⟨⟨M * N, fun n => ?_⟩, fun u a hu => hx.act _ _ (hy.act u a hu)⟩
  exact ((X n).opNorm_comp_le (Y n)).trans
    (mul_le_mul (hM n) (hN n) (norm_nonneg _) ((norm_nonneg _).trans (hM n)))

theorem StrongAction.add (hx : StrongAction (StrongApproximation J) X x)
    (hy : StrongAction (StrongApproximation J) Y y) :
    StrongAction (StrongApproximation J) (fun n => X n + Y n) (x + y) := by
  obtain ⟨M, hM⟩ := hx.bounded
  obtain ⟨N, hN⟩ := hy.bounded
  refine ⟨⟨M + N, fun n => (norm_add_le _ _).trans (add_le_add (hM n) (hN n))⟩, ?_⟩
  intro u a hu
  have ht := (hx.act u a hu).add (hy.act u a hu)
  rw [add_zero] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  simp only [add_apply, map_add, add_sub_add_comm]
  exact norm_add_le _ _

theorem StrongAction.smul (hx : StrongAction (StrongApproximation J) X x) (c : ℝ) :
    StrongAction (StrongApproximation J) (fun n => c • X n) (c • x) := by
  obtain ⟨M,hM⟩ := hx.bounded
  refine ⟨⟨‖c‖ * M, fun n => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _)⟩, ?_⟩
  intro u a hu
  have ht := (hx.act u a hu).const_mul ‖c‖
  rw [mul_zero] at ht
  refine ht.congr fun n => ?_
  simp only [smul_apply, map_smul, ← smul_sub, norm_smul]

namespace Fiber

variable {U W : Type*} [Fintype U] [DecidableEq U] [Fintype W]

theorem act_add (W : Type*) [Fintype W] (X Y : Matrix U U ℝ) :
    act W (X + Y) = act W X + act W Y := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro w
  rw [act_apply, add_apply, PiLp.add_apply, act_apply, act_apply, map_add]
  rfl

theorem act_smul (W : Type*) [Fintype W] (c : ℝ) (X : Matrix U U ℝ) :
    act W (c • X) = c • act W X := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro w
  rw [act_apply, smul_apply, PiLp.smul_apply, act_apply, map_smul]
  rfl

end Fiber
end Kosaki

namespace Mutual

variable {U A L : Type*} [DecidableEq L] (e : U ≃ A × L)

theorem readOn_add (X Y : Matrix U U ℝ) :
    readOn e (X + Y) = readOn e X + readOn e Y := by
  ext i j
  by_cases h : (e i).2 = (e j).2 <;> simp [readOn_apply, h]

theorem readOn_smul (c : ℝ) (X : Matrix U U ℝ) :
    readOn e (c • X) = c • readOn e X := by
  ext i j
  by_cases h : (e i).2 = (e j).2 <;> simp [readOn_apply, h]

end Mutual
end UniqueCFT.Entropy
end
