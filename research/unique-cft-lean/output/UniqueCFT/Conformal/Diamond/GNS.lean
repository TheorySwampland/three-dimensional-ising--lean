module

public import UniqueCFT.Field.GNS.Word
public import UniqueCFT.Conformal.Diamond.Ward

/-! The vacuum products needed by the diamond argument come from the
actual Wightman distributions. Any field extension with the same action
on cyclic words gives the same matrix elements, including all insertions
of a varied test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open GNS

variable {R : WightmanFamily 2} {A : RealTest → GNS.space R → GNS.space R} {n : ℕ}

/-- Schwartz representative of the transposed time derivative. -/
def timeTest (f : RealTest) : RealTest := -LineDeriv.lineDerivOp time f

theorem timeTest_apply (f : RealTest) (x : Point 2) :
    timeTest f x = shiftDerivative f time x := by
  simp only [timeTest, neg_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    shiftDerivative]

/-- The two partial products of the actual field word at every cut. -/
def gnsWord (ha : Acts R A) (f : Fin n → RealTest) :
    Word (vacuum R) (fun i => A (f i)) where
  left i := vector R (leftWord f i)
  right i := vector R (rightWord f i)
  first := by rw [leftWord_zero, vacuum]
  last := by rw [rightWord_last, vacuum]
  forward i := by rw [leftWord_succ, ha]
  backward i := by rw [rightWord_castSucc, ha]

/-- Joint Wightman readings of all single-insertion variations are
proved from the vacuum construction, with no local-domain input. -/
def gnsProduct (ha : Acts R A) (f g : Fin n → RealTest) : FieldWord (GNS.space R) R.W f g where
  Ω := vacuum R
  A i := A (f i)
  T i := A (timeTest (f i))
  B i := A (g i)
  word := gnsWord ha f
  realizes i h hh := (ha.insertion f i (g i) h hh).symm

/-- In particular, a word realization always exists on the actual
GNS space, before any extension to a larger energy domain is chosen. -/
def algebraicProduct (R : WightmanFamily 2) (f g : Fin n → RealTest) :
    FieldWord (GNS.space R) R.W f g :=
  gnsProduct (algebraic_acts R) f g

/-- Once an energy-domain extension is supplied, the only remaining
inputs are the local domain and covariance properties on these words. -/
theorem hasDiamondData_of_gns {Δ : ℝ} (ha : Acts R A)
    (h : ∀ (n : ℕ) (f : Fin n → RealTest), (∀ i, HasCompactSupport (f i : Point 2 → ℝ)) →
      ∀ g : Fin n → RealTest, (∀ i x, g i x = realTimeVariation Δ (f i) x) →
        (gnsProduct ha f g).LocalRealization Δ) :
    HasDiamondData (GNS.space R) Δ R.W :=
  fun n f hf g hg => ⟨gnsProduct ha f g, h n f hf g hg⟩

end UniqueCFT.Diamond
end
