module

public import UniqueCFT.Lattice.Report.Profile.PairMap
public import UniqueCFT.Analysis.Rigidity.Ward.Reciprocity
public import UniqueCFT.Analysis.Rigidity.Arc.Banach

/-! The two-point Ward law on a coefficient algebra forces
reciprocity for the unipotent step. Restrict scalars only in the
Ward equation. The pairing itself is bilinear over the algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open Rigidity.Ward Rigidity.Arc

theorem unitPoint_dot : unitPoint ⬝ᵥ unitPoint = 1 := by
  simp [unitPoint,dotProduct,Fin.sum_univ_succ]

variable {A E : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup E] [Module A E] [Module ℝ E] [IsScalarTower ℝ A E]
    [FiniteDimensional ℝ E]

def WardStep (t : ℝ) (m : ℕ) (U : Module.End A E) (K : Kernel (Fin 2) E A) : Prop :=
  let _ := inducedGroup E
  let _ := inducedSpace E
  let _ := inducedGroup A
  let _ := inducedSpace A
  WardLaw (generator t m (U.restrictScalars ℝ).toContinuousLinearMap) K

def realPair (H : E →ₗ[A] E →ₗ[A] A) : E →ₗ[ℝ] E →ₗ[ℝ] A :=
  LinearMap.mk₂ ℝ (fun u v => H u v)
    (by intros; simp only [map_add,LinearMap.add_apply])
    (by intros; simp only [LinearMap.map_smul_of_tower,LinearMap.smul_apply])
    (by intros; simp only [map_add])
    (by intros; simp only [LinearMap.map_smul_of_tower])

theorem WardStep.reciprocity {t : ℝ} {m : ℕ} {U : Module.End A E}
    {K : Kernel (Fin 2) E A} (h : WardStep t m U K)
    (ht : t ≠ 0) (hn : (U-1)^m = 0) (H : E →ₗ[A] E →ₗ[A] A)
    (he : ∀ u v, H u v = K (pairAt unitPoint) ![u,v]) (u v : E) :
    H (U u) v = H u (U v) := by
  let _ := inducedGroup E
  let _ := inducedSpace E
  let _ := inducedComplete E
  let _ := inducedGroup A
  let _ := inducedSpace A
  let R := (U.restrictScalars ℝ).toContinuousLinearMap
  have hp (j : ℕ) (x : E) : ((R-1)^j) x = ((U-1)^j) x := by
    induction j with
    | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
    | succ j ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih]
      rfl
  have hz : (R-1)^m = 0 := by
    ext x
    rw [hp,hn,LinearMap.zero_apply,zero_apply]
  exact reciprocal ht hz h unitPoint_dot (realPair H) he u v

end UniqueCFT.Report.Profile
end
