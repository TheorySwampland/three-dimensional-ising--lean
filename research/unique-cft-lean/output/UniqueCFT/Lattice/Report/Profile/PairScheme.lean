module

public import UniqueCFT.Lattice.Report.Profile.PairLimit
public import UniqueCFT.Lattice.Report.Profile.Result
public import UniqueCFT.Lattice.Report.Arc.Susceptibility
public import UniqueCFT.Lattice.Report.Null.StationaryLaw
public import UniqueCFT.Analysis.Rigidity.Arc.Banach

/-! The two marks and the algebra-valued vacuum define a pairing
on the punctured displacement space. The finite-ring output is
read in arbitrary real coordinates, without a chosen ring norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D Null Arc Null.Resampling Rigidity.Profile Filter
open scoped TensorProduct Topology

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

variable {A Y E : Type} [CommRing A] [Algebra ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Module A E] [IsScalarTower ℝ A E]
    (ℓ : Local A Y →ₗ[A] A) (J : E →ₗ[A] Local A Y) (C : E ≃ₗ[A] E)

def pairTable (l : A →ₗ[ℝ] ℝ) :=
  table (meanToMark ℓ) (markToMean l) (J.restrictScalars ℝ) (J.restrictScalars ℝ)

def pairCoupling : Bilinear E E ℝ ≃L[ℝ] Bilinear E E ℝ :=
  let T := (C.restrictScalars ℝ).toContinuousLinearEquiv
  coupling T T (ContinuousLinearEquiv.refl ℝ ℝ)

theorem pair_normalized (l : A →ₗ[ℝ] ℝ) (j : ℕ) (z : Site) (u v : E) :
    normalized (V := Bilinear E E ℝ) (pairCoupling C) (pairTable ℓ J l) j z u v =
      l (vacuumGrid ℓ J z ((C.symm.toLinearMap ^ j) u) ((C.symm.toLinearMap ^ j) v)) := by
  induction j generalizing u v with
  | zero =>
    rw [normalized,pow_zero,one_apply_eq_self,pow_zero,one_apply_eq_self,one_apply_eq_self]
    exact markToMean_apply _ _ _
  | succ j ih =>
    rw [normalized,pow_succ',mul_apply_eq_comp]
    change normalized (V := Bilinear E E ℝ) (pairCoupling C) (pairTable ℓ J l) j z
      (C.symm u) (C.symm v) = _
    rw [ih,pow_succ,mul_apply_eq_comp,mul_apply_eq_comp]
    rfl

variable {ℓ J C} {n : ℕ} {p : Point (Fin 3)}

theorem pair_reading (l : A →ₗ[ℝ] ℝ)
    (hs : Scheme (V := Bilinear E E ℝ) n (Rigidity.Profile.radial (Fin 3)) (pairCoupling C) (pairTable ℓ J l))
    (hp : p ≠ 0) (u v : E) :
    ∃ c : ℝ, Tendsto (fun j => l (pairSample ℓ J C n p j u v)) atTop (𝓝 c) := by
  have he : Continuous (fun F : Bilinear E E ℝ => F u v) :=
    (continuous_id.clm_apply continuous_const).clm_apply continuous_const
  have ht := (he.tendsto _).comp (hs.limit (x := p) (norm_pos_iff.mpr hp))
  refine ⟨_,ht.congr (fun j => ?_)⟩
  exact pair_normalized ℓ J C l j _ u v

theorem unitPoint_ne : unitPoint ≠ 0 := by
  intro he
  exact one_ne_zero (show (1:ℝ) = 0 from congrFun he 0)

end UniqueCFT.Report.Profile
end
