module

public import UniqueCFT.Conformal.Spectrum.Covariance
public import UniqueCFT.Conformal.Diamond.BoostGroup
public import UniqueCFT.Field.Spectrum.Packet

/-! The physical boost and the wedge boost are the same transformation
in the two coordinate systems. Its image of the magnetic local algebra
is obtained from its action on real Wightman tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D UniqueCFT.Geometry

variable (R : WightmanFamily 2)

def boostUnitary (j : Fin 2) (s : ℝ) : Wedge.Motion (space R) where
  toLinearEquiv := {
    ((Diamond.boostGroup R j).U s).toLinearMap with
    invFun := (Diamond.boostGroup R j).U (-s)
    left_inv := by
      intro x
      let U := Diamond.boostGroup R j
      change U.U (-s) (U.U s x) = _
      rw [← ContinuousLinearMap.comp_apply, ← U.add, neg_add_cancel, U.zero, one_apply_eq_self]
    right_inv := by
      intro x
      let U := Diamond.boostGroup R j
      change U.U s (U.U (-s) x) = _
      rw [← ContinuousLinearMap.comp_apply, ← U.add, add_neg_cancel, U.zero, one_apply_eq_self] }
  norm_map' := norm_group (Diamond.boostGroup R j) s

theorem boostUnitary_apply (j : Fin 2) (s : ℝ) (x : space R) :
    boostUnitary R j s x = (Diamond.boostGroup R j).U s x := rfl

theorem boostUnitary_vector (j : Fin 2) (s : ℝ) (u : List RealTest) :
    boostUnitary R j s (vector R u) = vector R (u.map (Diamond.boostTest j s)) :=
  Diamond.boostGroup_vector R j s u

@[simp] theorem boostUnitary_vacuum (j : Fin 2) (s : ℝ) :
    boostUnitary R j s (vacuum R) = vacuum R := boostUnitary_vector R j s []

namespace Edge

def boostLetter (j : Fin 2) (s : ℝ) : RealTest ≃ RealTest where
  toFun := Diamond.boostTest j s
  invFun := Diamond.boostTest j (-s)
  left_inv f := by
    exact (congrFun (Diamond.boostTest_add j (-s) s) f).symm.trans (by simp)
  right_inv f := by
    exact (congrFun (Diamond.boostTest_add j s (-s)) f).symm.trans (by simp)

theorem boost_relabel (j : Fin 2) (s : ℝ) :
    Relabel R (boostUnitary R j s) (boostLetter j s) :=
  boostUnitary_vector R j s

theorem boost_image (j : Fin 2) (s : ℝ) (O : Set (Point 2)) :
    Wedge.conjugate (boostUnitary R j s) (localAlg R O) =
      localAlg R (Diamond.boostEquiv j s '' O) :=
  (boost_relabel R j s).localAlg fun f =>
    supported_precompose (Diamond.boostEquiv j s).toHomeomorph (Diamond.boostTest_apply j s f)

theorem boost_nullFrame (s : ℝ) (x : Point 2) :
    Diamond.nullFrame (Diamond.boostEquiv 0 s x) =
      Wedge.boost (Real.exp s) (Diamond.nullFrame x) := by
  have he : Diamond.boostEquiv 0 s x =
      ![Real.cosh s * x 0 + Real.sinh s * x 1,
        Real.sinh s * x 0 + Real.cosh s * x 1, x 2] := by
    rw [Diamond.boostEquiv_apply]
    funext i
    simp only [Diamond.boost, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Diamond.space,
      Pi.single_apply]
    fin_cases i <;> norm_num [Diamond.time] <;> ring
  rw [he]
  ext <;> simp [Diamond.nullFrame, Wedge.boost,Wedge.ofSpaceTime,Real.cosh_eq,
    Real.sinh_eq,Real.exp_neg,div_eq_mul_inv] <;> ring

theorem localAlg_boost (s : ℝ) (O : Set Wedge.Point) :
    Wedge.conjugate (boostUnitary R 0 s) (localAlg R (Diamond.nullFrame ⁻¹' O)) =
      localAlg R (Diamond.nullFrame ⁻¹' (Wedge.boost (Real.exp s) '' O)) := by
  rw [boost_image]
  congr 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨Diamond.nullFrame y,hy,(boost_nullFrame s y).symm⟩
  · rintro ⟨y,hy,he⟩
    refine ⟨Diamond.nullFrame.symm y,by simpa only [Set.mem_preimage,
      ContinuousLinearEquiv.apply_symm_apply] using hy,Diamond.nullFrame.injective ?_⟩
    rwa [boost_nullFrame, ContinuousLinearEquiv.apply_symm_apply]

end Edge
end UniqueCFT.GNS.Spectrum
end
