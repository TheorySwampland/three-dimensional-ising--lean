module

public import UniqueCFT.Selection.Loop.Join.Mean
public import UniqueCFT.Entropy.Repair.Join.Internal

/-! At the three internal joins decompose the actual price into
the two signed charges, with their original directions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop.Join

open MeasureTheory Real Entropy Entropy.Repair Entropy.Repair.Join AngularProbe
open UniqueCFT.Geometry UniqueCFT.Geometry.FourArc Entropy.Sweep

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile}
    {S : Finset Site → ℝ} {M : ℝ}

omit [MeasurableSpace Ω] in
theorem body (a : RepairAperture P) (t : ℕ → ℝ) (ij : ℕ × ℕ) (z : Sample Ω) :
    (patch a t ij z).body = FourArc.region (exp (t ij.2)*innerRadius (t ij.2) z)
      (exp (t ij.2)*capRadius (t ij.2) z) (a.angle ij.1) :=
  (patch_chart (mul_pos (exp_pos _) (inner_pos _ z)) (mul_pos (exp_pos _) (cap_pos _ z))
    (a.tiny ij.1)).body_eq

theorem pair₁ (S : Finset Site → ℝ) (N R r a β : ℝ) :
    jointLoss S (FourArc.region (N*R) (N*r) a) N R r (p₁ R r a) (n₁ a) (-1) a β =
      cap₁.cost S N R r a β + inner₁.cost S N R r a β := by
  rw [jointLoss,mul_add,mul_add,neg_neg]
  rfl

theorem pair₂ (S : Finset Site → ℝ) (N R r a β : ℝ) :
    jointLoss S (FourArc.region (N*R) (N*r) a) N R r (p₂ R r a) (n₂ a) 1 a β =
      cap₂.cost S N R r a β + inner₂.cost S N R r a β := by
  rw [jointLoss,mul_add,mul_add]
  rfl

theorem pair₃ (S : Finset Site → ℝ) (N R r a β : ℝ) :
    jointLoss S (FourArc.region (N*R) (N*r) a) N R r (p₃ R r a) (n₃ a) (-1) a β =
      cap₃.cost S N R r a β + inner₃.cost S N R r a β := by
  rw [jointLoss,mul_add,mul_add,neg_neg]
  rfl

theorem opposite_eq (Q : AngularProbe P Ω) (d : LoopData P S M) (a : RepairAperture P)
    (t : ℕ → ℝ) :
    Q.oppositePrice d a t = fun ij z =>
      (price cap₁ Q S a t ij z + price inner₁ Q S a t ij z) +
      (price cap₂ Q S a t ij z + price inner₂ Q S a t ij z) +
      (price cap₃ Q S a t ij z + price inner₃ Q S a t ij z) := by
  funext ij z
  simp only [oppositePrice,body,RepairAperture.atPair,pair₁,pair₂,pair₃,price]

end UniqueCFT.Selection.Loop.Join
end
