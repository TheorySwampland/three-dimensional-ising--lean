module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Bridge.Basic
public import StressTensor.IsingIII.WardCharge.Observable.Local.Side.Basic
public import UniqueCFT.Conformal.Domain.TraceFrame

/-! A common complex time disk for all the spatial displacements
of a marked insertion, including either endpoint of the word. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Slice

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTInfra.Foundation.Tube OPE.Buffered.Tube
open UniqueCFT.Diamond.Domain.Magnetic
open Plane (Place)
open scoped Topology

variable {n : ℕ} {Λ : Type*} {i : Fin n} {z : Position n} {r : ℝ}

/-- The inserted configuration, with a fixed choice of order. -/
def placed (b : Bool) (i : Fin n) (z : Position n) (q : ℂ) (y : Place) : Position (n+1) :=
  (slot b i).insertNth (z i + ![q, (y 0 : ℂ), (y 1 : ℂ)]) z

def Admissible (i : Fin n) (z : Position n) (r : ℝ) : Prop :=
  ∀ q ∈ Side.offAxis r, ∀ y, placed (decide (0 < q.im)) i z q y ∈ forwardTube 2 (n+1)

theorem kernel_apply (W : JointDistribution 2 Λ) (l : Fin n → Λ) (a : Λ) (i : Fin n)
    (z : Position n) (q : ℂ) (y : Place) :
    Bridge.kernel W l a i z q y =
      point (Separation.branch W l a i (decide (0 < q.im)))
        (placed (decide (0 < q.im)) i z q y) := rfl

/-- The radius depends only on the outer points and the marked index. -/
theorem exists_radius (i : Fin n) (hz : z ∈ forwardTube 2 n) :
    ∃ r : ℝ, 0 < r ∧ Admissible i z r := by
  obtain ⟨u,hu,h₁⟩ := exists_insert false i hz
  obtain ⟨v,hv,h₂⟩ := exists_insert true i hz
  have hm (b : Bool) (ε : ℝ) (hε : 0 < ε) (h : ε ≤ min u v) (w : Point 2) :
      insertPoint b i z ε w ∈ forwardTube 2 (n+1) := by
    cases b
    · exact h₁ ε hε (h.trans (min_le_left _ _)) w
    · exact h₂ ε hε (h.trans (min_le_right _ _)) w
  refine ⟨min u v, lt_min hu hv, fun q hq y => ?_⟩
  let b := decide (0 < q.im)
  have hs : side b * |q.im| = q.im := by
    rcases lt_or_gt_of_ne hq.2 with hn | hp
    · simp [b, side, not_lt.mpr hn.le, abs_of_neg hn]
    · simp [b, side, hp, abs_of_pos hp]
  have he : offset b |q.im| (Fin.cons q.re y) = ![q, (y 0 : ℂ), (y 1 : ℂ)] := by
    rw [Bridge.offset_cons, ← Complex.ofReal_mul, hs, Complex.re_add_im]
  have h := hm b _ (abs_pos.mpr hq.2) ((Complex.abs_im_le_norm q).trans hq.1.le)
    (Fin.cons q.re y)
  rw [insertPoint, he] at h
  exact h

#check @placed
#print axioms placed
#check @Admissible
#print axioms Admissible
#check @kernel_apply
#print axioms kernel_apply
#check @exists_radius
#print axioms exists_radius

end StressTensor.IsingIII.WardCharge.Observable.Local.Slice
end
