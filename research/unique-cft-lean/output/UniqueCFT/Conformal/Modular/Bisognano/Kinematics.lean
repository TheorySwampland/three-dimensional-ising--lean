module

public import UniqueCFT.Conformal.Modular.Bisognano.Ground
public import UniqueCFT.Conformal.Modular.Bisognano.Weyl
public import UniqueCFT.Conformal.Modular.Inclusion.Cut
public import UniqueCFT.Conformal.Modular.Inclusion.PathAxis

/-!
# Magnetic null-cut dynamics

The kinematics of every magnetic tangent are realized by actual
translations, Lorentz transformations and the canonical modular
operators in the same vacuum. Passing from these data to duality of
general null cuts additionally uses planar duality.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Bisognano

open UniqueCFT.Geometry QFTInfra.Foundation QFTInfra.WightmanAxiom GNS GNS.Spectrum
open GNS.Spectrum.Wick UniqueCFT.Modular.Inclusion
open scoped InnerProductSpace

variable {n : ℕ} {E : Euclidean 2} {R : WightmanFamily 2}

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)

def kinematics : Kinematics (ground hμ hR) where
  weyl := weyl R
  vacuum_weyl := vacuum_weyl R
  vacuum_vertical := vacuum_vertical R
  weyl_image a b O _ := weyl_image R a b O
  vertical_image c O _ := vertical_image R c O
  boost_image _ hr O _ := ground_boost_image hμ hR hr O
  boost_weyl r hr a b := by
    rw [ground_boost]
    exact boost_weyl R r hr a b
  boost_vertical r hr c := by
    rw [ground_boost]
    exact boost_vertical R r hr c
  mirror_image O _ := ground_mirror_image hμ hR O

/-- A nonnegative profile has a positive-energy shift on the GNS space. -/
def profileAxis {f : Wedge.Profile} (hf : Wedge.Allowed f) (hp : 0 ≤ f) :
    Diamond.Domain.TubeAxis (GNS.space R) :=
  pathAxis (ground hμ hR).base ((ground hμ hR).standardCut hf)
    ((ground hμ hR).net.cut_anti hp) ((kinematics hμ hR).positive_half hp)
    ((kinematics hμ hR).route hf).path

theorem profileAxis_real {f : Wedge.Profile} (hf : Wedge.Allowed f) (hp : 0 ≤ f)
    (t : ℝ) (x : GNS.space R) :
    (profileAxis hμ hR hf hp).act t x = (kinematics hμ hR).profile f t x :=
  pathAxis_real _ _ _ _ ((kinematics hμ hR).route hf).path t x

def cutData (hp : ∀ f, Wedge.Roof f → Wedge.GenericPlane (ground hμ hR).net f) :
    Wedge.CutData (kinematics hμ hR).system :=
  (kinematics hμ hR).cutData _ (ground_covariant hμ hR) hp

end UniqueCFT.Modular.Bisognano
end
