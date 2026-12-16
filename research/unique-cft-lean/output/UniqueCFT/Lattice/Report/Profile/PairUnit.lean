module

public import UniqueCFT.Lattice.Report.Profile.PairReciprocity
public import UniqueCFT.Lattice.Report.Profile.ManyLimit

/-! The bilinear limit at unit distance is the two-slot value of
the many-point kernel. Both use the very same lattice sample. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open Null Rigidity.Profile Rigidity.Ward Filter

variable {A Y E : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup E] [Module A E] {n : ℕ}
    {ℓ : Arc.Local A Y →ₗ[A] A} {J : E →ₗ[A] Arc.Local A Y} {C : E ≃ₗ[A] E}
    {H : E →ₗ[A] E →ₗ[A] A}

theorem PairLimit.at_unit (h : PairLimit ℓ J C n unitPoint H) {k : (Fin 2 → E) → A}
    (hk : ManyLimit ℓ J C n (pairAt unitPoint) k) (u v : E) :
    H u v = k ![u,v] := by
  refine Arc.RowLimit.unique ?_ (hk ![u,v])
  apply (h u v).congr
  refine Eventually.of_forall fun j => ?_
  rw [pairSample_apply]
  apply congrArg ℓ
  refine eval_ext fun x => ?_
  have hzero : Projection.shift (cell n j (0 : Point (Fin 3))) x = x := by
    funext i
    have h₀ : cell n j (0 : Point (Fin 3)) = 0 := by
      funext k
      simp [cell]
    rw [h₀,Projection.shift,zero_add]
  rw [Arc.eval_prod,Arc.Far.eval_bundle,Fin.prod_univ_two]
  simp only [←cell_place,pair_left,pair_right,shiftA_eval,hzero]
  rfl

variable [Module ℝ E] [IsScalarTower ℝ A E] [FiniteDimensional ℝ E]

theorem PairLimit.reciprocity (h : PairLimit ℓ J C n unitPoint H)
    {K : Kernel (Fin 2) E A} {U : Module.End A E} {t : ℝ} {m : ℕ}
    (hk : ManyLimit ℓ J C n (pairAt unitPoint) (K (pairAt unitPoint)))
    (hw : WardStep t m U K) (ht : t ≠ 0) (hn : (U-1)^m = 0) (u v : E) :
    H (U u) v = H u (U v) :=
  hw.reciprocity ht hn H (h.at_unit hk) u v

end UniqueCFT.Report.Profile
end
