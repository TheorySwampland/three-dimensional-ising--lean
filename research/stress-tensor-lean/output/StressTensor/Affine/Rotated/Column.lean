module

public import StressTensor.Affine.Rotated.Panel
public import StressTensor.Affine.Exchange.Rows

/-! Inversion acts on the full pair of independent grid orders. The
rows use a commensurate frame and the column uses the axial orientation.
Only the relative row offset changes under inversion about the column. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated.Frame

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Local (doubleIncrement)
open Exchange

variable {s r : ℕ} (f : Frame s) {x y : Site}

theorem centers_neg (r : ℕ) (hs : Odd s) (hy : y = -x) (z : Site) :
    z ∈ f.centers (box r) x ↔ -z ∈ f.centers (box r) y := by
  subst y
  simp only [centers, Finset.mem_insert, Finset.mem_image, neg_eq_zero]
  apply or_congr_right
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨-i,(symmetric_box _ _).mp hi,by rw [show -i - -x = -(i-x) by abel, f.index_neg hs]⟩
  rintro ⟨i,hi,h⟩
  refine ⟨-i,(symmetric_box _ _).mp hi,?_⟩
  rw [show -i - x = -(i - -x) by abel, f.index_neg hs, h, neg_neg]

def reflection (r : ℕ) (hs : Odd s) (hy : y = -x) :
    f.Label (box r) x ≃ f.Label (box r) y :=
  Equiv.subtypeEquiv (Equiv.neg Site) (f.centers_neg r hs hy)

theorem reflection_origin (r : ℕ) (hs : Odd s) (hy : y = -x) :
    f.reflection r hs hy (f.origin (box r) x) = f.origin (box r) y :=
  Subtype.ext (neg_zero : -(0 : Site) = 0)

theorem reflection_label (r : ℕ) (hs : Odd s) (hy : y = -x) (i : ↥(box r)) :
    f.label (box r) y (reflectedSite r i) = f.reflection r hs hy (f.label (box r) x i) := by
  apply Subtype.ext
  change f.index (-i.val-y) = -f.index (i.val-x)
  rw [hy, show -i.val - -x = -(i.val-x) by abel, f.index_neg hs]

variable (ν : CriticalState) (D : Finset Site) (b : ℝ)

def cross (x y : Site) : Operator :=
  doubleIncrement (grid ν D (fun _ => b) (f.label D x) (Affine.label D s y))
    (f.origin D x) (Affine.origin D s y)

def row (A : Tensor) (x : Site) : Reading :=
  f.cross ν D b x 0 (velocity A 0)

theorem cross_local (x y : Site) (u : Speed) :
    UniqueCFT.Mixing.SpinLocal D (f.cross ν D b x y u) :=
  double_local _ (grid_local _ _ _ _ _) _ _ _

theorem row_reflect (r : ℕ) (hs : Odd s) (A : Tensor) (x : Site) (σ : SpinConfiguration) :
    f.row ν (box r) b A x (σ ∘ Neg.neg) = f.row ν (box r) b A (-x) σ := by
  have hy : (0 : Site) = -0 := neg_zero.symm
  have he := grid_inversion ν (fun _ => b) (symmetric_box r) A
    (f.label (box r) x) (Affine.label (box r) s 0)
    (f.label (box r) (-x)) (Affine.label (box r) s 0)
    (f.reflection r hs rfl) (reflectedLabel r hs hy)
    (f.reflection_label r hs rfl) (reflected_label r hs hy)
    (f.origin (box r) x) (Affine.origin (box r) s 0) σ
  rw [f.reflection_origin, reflected_origin] at he
  exact he

theorem column (r : ℕ) (hs : Odd s) (A : Tensor) (L : ℕ) :
    LocalColumn ν r 0 (fun i : ↥(box L) => i.val)
      (fun i => f.row ν (box r) b A i.val) := by
  constructor
  · intro i
    rw [ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid.translate_zero]
    exact f.cross_local _ _ _ _ _ _
  · intro i
    exact grid_even _ _ _ _ _ _ _
  · intro i
    exact double_zero (grid_local _ _ _ _ _) (fun _ _ v => centered_mean _ _ _ _ v) _ _ _
  · refine ⟨reflectedSite L, fun i => ?_, fun i σ => ?_⟩
    · change -i.val = _
      rw [zero_sub, zero_add]
    simp only [zero_sub,zero_add]
    exact f.row_reflect ν b r hs A i.val σ

end StressTensor.Affine.Rotated.Frame
end
