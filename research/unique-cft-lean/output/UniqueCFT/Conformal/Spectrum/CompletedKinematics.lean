module

public import UniqueCFT.Conformal.Spectrum.CompletedGround
public import UniqueCFT.Conformal.Spectrum.Conjugate
public import UniqueCFT.Conformal.Modular.Bisognano.Kinematics

/-! Null-cut kinematics and positive profile axes on the completed net. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open UniqueCFT.Geometry QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Modular UniqueCFT.Modular.Bisognano UniqueCFT.Modular.Inclusion

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

theorem completed_boost_image {r : ℝ} (hr : 0 < r) (S : Set Wedge.Point) :
    Wedge.conjugate (boostAt (completedGround hμ hR).vacuum ((completedGround hμ hR).net.cut 0) r)
      ((completedGround hμ hR).net.alg S) =
        (completedGround hμ hR).net.alg (Wedge.boost r '' S) := by
  rw [completed_boost,← ground_boost hμ hR]
  exact Completion.boost_conjugate (N := (ground hμ hR).net) hr
    (fun T _ => ground_boost_image hμ hR hr T) S

theorem completed_mirror_image (S : Set Wedge.Point) :
    (mirror (completedGround hμ hR).base).image ((completedGround hμ hR).net.alg S) =
      (completedGround hμ hR).net.alg (Wedge.reflect ⁻¹' S) := by
  rw [completed_mirror,← ground_mirror hμ hR]
  exact Completion.anti_image (N := (ground hμ hR).net)
    (fun T _ => ground_mirror_image hμ hR T) S

def completedKinematics : Kinematics (completedGround hμ hR) where
  weyl := weyl R
  vacuum_weyl := vacuum_weyl R
  vacuum_vertical := vacuum_vertical R
  weyl_image a b S _ := Completion.null_conjugate (N := (ground hμ hR).net)
    a b (a*b) (fun T _ => weyl_image R a b T) S
  vertical_image c S _ := Completion.null_conjugate (N := (ground hμ hR).net)
    0 0 c (fun T _ => vertical_image R c T) S
  boost_image _ hr S _ := completed_boost_image hμ hR hr S
  boost_weyl r hr a b := by
    rw [completed_boost]
    exact boost_weyl R r hr a b
  boost_vertical r hr c := by
    rw [completed_boost]
    exact boost_vertical R r hr c
  mirror_image S _ := completed_mirror_image hμ hR S

def completedAxis {f : Wedge.Profile} (hf : Wedge.Allowed f) (hp : 0 ≤ f) :
    Diamond.Domain.TubeAxis (space R) :=
  pathAxis (completedGround hμ hR).base ((completedGround hμ hR).standardCut hf)
    ((completedGround hμ hR).net.cut_anti hp) ((completedKinematics hμ hR).positive_half hp)
    ((completedKinematics hμ hR).route hf).path

theorem completedAxis_real {f : Wedge.Profile} (hf : Wedge.Allowed f) (hp : 0 ≤ f)
    (t : ℝ) (x : space R) :
    (completedAxis hμ hR hf hp).act t x = (completedKinematics hμ hR).profile f t x :=
  pathAxis_real _ _ _ _ ((completedKinematics hμ hR).route hf).path t x

def completedCutData (hp : ∀ f, Wedge.Roof f → Wedge.GenericPlane (completedGround hμ hR).net f) :
    Wedge.CutData (completedKinematics hμ hR).system :=
  (completedKinematics hμ hR).cutData _ (completed_covariant hμ hR) hp

end UniqueCFT.GNS.Spectrum
end
