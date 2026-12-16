module

public import UniqueCFT.Entropy.Kosaki.Coupling
public import UniqueCFT.Entropy.Kosaki.Draw
public import UniqueCFT.Lattice.Strip.Window.Keep.Permutation

/-! Comparison maps are adjoints of the observation isometries.
A finite regrouping that preserves scalar readings therefore transports
the comparison maps themselves. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Keep

open Entropy Entropy.Kosaki ContinuousLinearMap
open scoped RealInnerProductSpace

variable {H K : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)]
    [∀ n, CompleteSpace (H n)] [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace ℝ (K n)]
    [∀ n, CompleteSpace (K n)] {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

theorem compare_reindex (A : HilbertCoupling H E G) (B : HilbertCoupling K E G)
    (hl : A.limit = B.limit) (n : ℕ) (e : H n ≃ₗᵢ[ℝ] K n)
    (ho : ∀ x, B.observation n (e x) = A.observation n x) (z : E) :
    e (A.compare n z) = B.compare n z := by
  apply ext_inner_left ℝ
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [e.inner_map_map, HilbertCoupling.compare, HilbertCoupling.compare, comp_apply,
    comp_apply, adjoint_inner_right, adjoint_inner_right]
  exact congrArg₂ (inner ℝ) (ho x).symm (congrArg (fun f => f z) hl)

variable {W I V J S T : Type*} [Fintype W] [Fintype I] [Fintype V] [Fintype J]
    [Fintype S] [Fintype T] {f : FiberSpace W I} {g : FiberSpace V J} {ρ : S → T → ℝ}

theorem read_reindex (A : VacuumChart ρ f) (B : VacuumChart ρ g)
    (hf : ∀ w i, 0 < f w i) (hg : ∀ v j, 0 < g v j) (x : FiberSpace W I) :
    B.read (changeIndex (A.e.trans B.e.symm) x) = A.read x := by
  funext s t
  have he (C : VacuumChart ρ f) :
      f (C.e.symm (s,t)).1 (C.e.symm (s,t)).2 ^ 2 =
        Transfer.row ρ s * Transfer.col ρ t := by
    simpa only [Prod.mk.eta, Equiv.apply_symm_apply] using
      (C.mass (C.e.symm (s,t)).1 (C.e.symm (s,t)).2).symm
  have he' : g (B.e.symm (s,t)).1 (B.e.symm (s,t)).2 ^ 2 =
      Transfer.row ρ s * Transfer.col ρ t := by
    simpa only [Prod.mk.eta, Equiv.apply_symm_apply] using
      (B.mass (B.e.symm (s,t)).1 (B.e.symm (s,t)).2).symm
  have hw := (sq_eq_sq₀ (hg _ _).le (hf _ _).le).mp (he'.trans (he A).symm)
  simp only [VacuumChart.read, changeIndex_apply, Prod.mk.eta, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.apply_symm_apply, hw]

end UniqueCFT.StripWindow.Keep
end
