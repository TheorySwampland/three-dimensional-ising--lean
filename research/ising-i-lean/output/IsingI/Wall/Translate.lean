module

public import IsingI.Wall.Basic
import IsingI.Barrier.GKS

/-! Translation of a finite wall witness into a larger box. Positive fields
and couplings outside the translated copy can only increase the response. -/

@[expose] public section
noncomputable section
namespace IsingI.Wall

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

open Filter

theorem translate_mean_le {D E : Finset Site} (z : Site) (hz : ∀ x ∈ D, x + z ∈ E)
    {g : ↥D → ℝ} {h : ↥E → ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hgh : ∀ x : ↥D, g x ≤ h ⟨x.val + z, hz _ x.property⟩) (x : ↥D) :
    mean (J D) g x ≤ mean (J E) h ⟨x.val + z, hz _ x.property⟩ := by
  let e : ↥D ↪ ↥E := {
    toFun y := ⟨y.val + z, hz _ y.property⟩
    inj' := fun _ _ h => Subtype.ext (add_right_cancel (congrArg Subtype.val h)) }
  have he (a b : ↥D) : J D a b ≤ J E (e a) (e b) := by
    apply le_of_eq
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = if b.val + z = a.val + z + Pi.single i 1 then criticalBeta else 0
    simp only [add_right_comm a.val z, add_left_inj]
  exact Barrier.mean_le_of_embedding e (J_nonneg D) (J_nonneg E) hg hh he hgh x

/-- Failure of a uniform wall bound at depth n supplies enough translates
to cover the entire interior of a large finite layer. -/
theorem eventually_above {n : ℕ} {A : ℝ} (h : ¬AtLevel n A) :
    ∀ᶠ N : ℕ in atTop, ∀ y : ↥(box (2 * N)), y.val ∈ box N → y.val 0 = (n : ℤ) →
      A < mean (J (box (2 * N))) (wall (box (2 * N))) y := by
  unfold AtLevel at h
  push Not at h
  obtain ⟨D, x, hx, hgt⟩ := h
  filter_upwards [eventually_ge_atTop (D.sup fun w => latticeRadius (w - x.val))]
    with N hN y hy hy0
  let z := y.val - x.val
  have hz0 : z 0 = 0 := by simp [z, hy0, hx]
  have hz (w : Site) (hw : w ∈ D) : w + z ∈ box (2 * N) := by
    have hd : w - x.val ∈ box N := mem_box_iff_latticeRadius_le.mpr
      ((Finset.le_sup (f := fun t => latticeRadius (t - x.val)) hw).trans hN)
    rw [show w + z = (w - x.val) + y.val by unfold z; abel]
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hd hy ⊢
    intro i
    specialize hd i
    specialize hy i
    rw [Pi.add_apply]
    constructor <;> omega
  have hwall (w : ↥D) : wall D w ≤ wall (box (2 * N)) ⟨w.val + z, hz _ w.property⟩ := by
    simp [wall, hz0]
  have hxy : (⟨x.val + z, hz _ x.property⟩ : ↥(box (2 * N))) = y := by
    apply Subtype.ext
    exact add_sub_cancel _ _
  have hle := translate_mean_le z hz (wall_nonneg D) (wall_nonneg _) hwall x
  rw [hxy] at hle
  exact hgt.trans_le hle

end IsingI.Wall
end
