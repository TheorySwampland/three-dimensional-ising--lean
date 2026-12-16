module

public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectCurve
public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectEdgeBound

/-! Use the larger endpoint value to choose a common pair of levels.
The change of parameter on the other endpoint consumes at most half
the allowed logarithmic error. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Pass

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {U : ℕ → E → E} {N : ℕ} {q R δ ε : ℝ}
    {F : E → ℝ} {x y : E}

theorem curve_edge (hq : q ∈ Ioo (0:ℝ) 1) (hR : 0 < R) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (ht : ∀ n, Tower S N q R δ U n)
    (hp : ∀ t ∈ Ioc (0:ℝ) R, ∀ i : ℕ, t ≤ q^i*R → ∀ j ≤ i+1,
      -(ε/2)*(-Real.log t) ≤ lowerAt N q R δ j)
    (hx : x ∈ S) (hy : y ∈ S) (hFx : F x ∈ Ioc (0:ℝ) R)
    (hFy : F y ∈ Ioc (0:ℝ) R) (hd : |F y-F x| ≤ ‖y-x‖)
    (hbound : 2*δ/(1-q) ≤ ε/2*(-Real.log R)) :
    -ε*min (-Real.log (F x)) (-Real.log (F y))*‖y-x‖^2 ≤
      ⟪y-x,curve q R U (F y) y-curve q R U (F x) x⟫ := by
  have hs : max (F x) (F y) ∈ Ioc (0:ℝ) R :=
    ⟨lt_max_of_lt_left hFx.1,max_le hFx.2 hFy.2⟩
  obtain ⟨i,a,ha,_,hi,he⟩ := curve_index hq hR hs U
  have h₁ := curve_change (U := U) (x := x) (δ := δ) hq hR hFx hs
    (fun k => (ht (k+1)).move k (Nat.lt_succ_self k) x hx)
  have h₂ := curve_change (U := U) (x := y) (δ := δ) hq hR hFy hs
    (fun k => (ht (k+1)).move k (Nat.lt_succ_self k) y hy)
  apply compare_edge hq.2 hδ hε hFx hFy hbound hd _ h₁ h₂
  rw [he y,he x]
  exact (ht (i+1)).edge (hp _ hs i hi) hx hy ha

end UniqueCFT.Rigidity.Velocity.Pass
end
