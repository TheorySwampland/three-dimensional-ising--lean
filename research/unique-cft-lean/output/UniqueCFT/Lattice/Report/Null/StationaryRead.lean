module

public import UniqueCFT.Lattice.Report.Null.QuotientParity
import Mathlib.Tactic.Abel

/-! Every stationary linear functional killing the invisible subspace
factors through the readout at residual multiplier one. In normalized
coordinates it can be evaluated on the original section. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

variable {A E N H V : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup E] [Module A E]
    [AddCommGroup N] [Module A N] [AddCommGroup H] [Module A H]
    [AddCommGroup V] [Module A V]
    {B : Base A} {D : Mode A E N H} {P : System B D}

private theorem stationary_zero (m : Marker P) (hd : D.value = 1) (X : E →ₗ[A] V)
    (hs : ∀ n, X (P.σ n) = 0) (hr : ∀ x, X (P.R x) = X x) (hm : ∀ y, X (m.M y) = 0) :
    X = 0 := by
  have small (k : ℕ) : B.Small k X := by
    induction k with
    | zero =>
      intro x
      rw [Base.layer_zero]
      exact Submodule.mem_top
    | succ k ih =>
      intro x
      obtain ⟨n,hn⟩ := D.right x
      have h₁ := ih.push (P.lift n)
      have h₂ := ih.push (P.near (D.G x))
      have h₃ := ih.push (m.Mbase (D.m x))
      rw [add_comm 1 k] at h₁ h₂ h₃
      let W := B.layer V (k+1)
      have hx := W.sub_mem (W.sub_mem h₁ h₂) h₃
      simp only [LinearMap.sub_apply,hn,hd,one_smul,map_sub,hr,hs,hm] at hx
      convert hx using 1
      abel
  exact (small B.order).order_eq_zero

theorem Marker.stationary_section (m : Marker P) (hm : ∀ y, m.L (D.U y) = y)
    (hd : D.value = 1) (ℓ : E →ₗ[A] V) (hr : ∀ x, ℓ (P.R x) = ℓ x)
    (hs : ∀ n, ℓ (P.σ n) = 0) (x : E) :
    ℓ x = ℓ (D.U (m.L x)) := by
  have he (y : H) : ℓ (m.M (m.C y)) = ℓ (m.M y) := by
    obtain ⟨n,hn⟩ := m.RM y
    have h := hs n
    rw [hn,map_sub,hr] at h
    exact (sub_eq_zero.mp h).symm
  have hz : ℓ - ℓ.comp (m.M.comp m.L) = 0 := by
    refine stationary_zero m hd _ (fun n => ?_) (fun z => ?_) (fun y => ?_)
    · simp only [LinearMap.sub_apply,LinearMap.comp_apply,hs,m.Lσ,map_zero,sub_self]
    · simp only [LinearMap.sub_apply,LinearMap.comp_apply,hr,m.LR,he]
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,m.LM,sub_self]
  have hu (z : E) : ℓ z = ℓ (m.M (m.L z)) :=
    sub_eq_zero.mp (LinearMap.congr_fun hz z)
  have hv := hu (D.U (m.L x))
  rw [hm] at hv
  exact (hu x).trans hv.symm

end UniqueCFT.Report.Null
end
