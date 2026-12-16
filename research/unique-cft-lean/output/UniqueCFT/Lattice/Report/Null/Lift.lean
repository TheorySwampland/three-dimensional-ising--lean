module

public import UniqueCFT.Lattice.Report.Null.Ring
import Mathlib.Tactic.Abel

/-! A lift whose leading term is the real inclusion generates the
whole invisible module if each associated graded class is invisible
at the base point. The correction terminates at the nilpotence order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Base

variable {A : Type} [CommRing A] [Algebra ℝ A] {B : Base A}
    {E F : Type} [AddCommGroup E] [AddCommGroup F] [Module A E] [Module A F]
    {ι σ : E →ₗ[A] F} {Nq : Submodule A F}

theorem range_lift (hσ : B.Small 1 (σ - ι)) (hN : ∀ y, σ y ∈ Nq)
    (h : ∀ k x, x ∈ Nq → x ∈ B.layer F k →
      ∃ y, y ∈ B.layer E k ∧ x - ι y ∈ B.layer F (k+1)) :
    Nq = LinearMap.range σ := by
  apply le_antisymm
  · intro x hx
    have step (k : ℕ) : ∃ y, x - σ y ∈ B.layer F k := by
      induction k with
      | zero => exact ⟨0,by simp⟩
      | succ k ih =>
        obtain ⟨y,hy⟩ := ih
        obtain ⟨z,hz,hr⟩ := h k (x - σ y) (Nq.sub_mem hx (hN y)) hy
        refine ⟨y+z,?_⟩
        have hs := (B.layer F (k+1)).sub_mem hr (hσ.push hz)
        rw [LinearMap.sub_apply] at hs
        rw [map_add,show x-(σ y + σ z) = x-σ y-ι z-(σ z-ι z) by abel]
        exact hs
    obtain ⟨y,hy⟩ := step B.order
    rw [layer_order,Submodule.mem_bot,sub_eq_zero] at hy
    exact ⟨y,hy.symm⟩
  rintro _ ⟨y,rfl⟩
  exact hN y

theorem range_lift_projection (hσ : B.Small 1 (σ - ι)) (hN : ∀ y, σ y ∈ Nq)
    (π : F →ₗ[A] E)
    (h : ∀ k x, x ∈ Nq → x ∈ B.layer F k → x - ι (π x) ∈ B.layer F (k+1)) :
    Nq = LinearMap.range σ :=
  range_lift hσ hN fun k x hx hk => ⟨π x,B.push π hk,h k x hx hk⟩

end UniqueCFT.Report.Null.Base
end
