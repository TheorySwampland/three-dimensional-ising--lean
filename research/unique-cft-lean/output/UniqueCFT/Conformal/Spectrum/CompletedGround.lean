module

public import UniqueCFT.Conformal.Spectrum.Vertical
public import UniqueCFT.Conformal.Modular.Bisognano.Ground

/-! The additive completion on the real reconstructed Hilbert space.
It has the same standard right and left wedges, boosts, reflection,
translations and vacuum as the magnetic net. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open UniqueCFT.Geometry QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Modular UniqueCFT.Modular.Bisognano UniqueCFT.Modular.Inclusion

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

theorem ground_separates : Completion.Separates (ground hμ hR).net :=
  Completion.separates R (ground_covariant hμ hR) (SpatialRotation.image R)
    (ground_duality hμ hR)

def completedGround : Ground (space R) where
  net := Completion.net (ground hμ hR).net
  vacuum := GNS.vacuum R
  cyclic := fun S ho hn => Entropy.PulseWord.Algebra.Cyclic.mono
    ((ground hμ hR).cyclic S ho hn) (Completion.le_net (ground hμ hR).locality S)
  locality := Completion.locality (ground hμ hR).locality (ground_separates hμ hR)

theorem ground_le (S : Set Wedge.Point) :
    (ground hμ hR).net.alg S ≤ (completedGround hμ hR).net.alg S :=
  Completion.le_net (ground hμ hR).locality S

theorem completed_covariant :
    (Diamond.wedgeTranslation R).Covariant (completedGround hμ hR).net.alg :=
  Completion.covariant R (ground_covariant hμ hR)

theorem completed_left :
    (completedGround hμ hR).net.alg (Wedge.opposite 0) =
      (ground hμ hR).net.alg (Wedge.opposite 0) :=
  Completion.eq_of_duality (ground hμ hR).locality (Wedge.isOpen_opposite _)
    (Wedge.isOpen_region _) (fun _ hx _ hy =>
      Completion.spacelike_swap (Wedge.spacelike_opposite hy hx)) (ground_duality hμ hR)

theorem completed_right :
    (completedGround hμ hR).net.cut 0 = (ground hμ hR).net.cut 0 := by
  apply Completion.eq_of_duality (ground hμ hR).locality (Wedge.isOpen_region _)
    (Wedge.isOpen_opposite _) (fun _ hx _ hy => Wedge.spacelike_opposite hx hy)
  rw [← ground_duality,VonNeumannAlgebra.commutant_commutant]
  rfl

theorem completed_duality : ((completedGround hμ hR).net.cut 0).commutant =
    (completedGround hμ hR).net.alg (Wedge.opposite 0) := by
  rw [completed_right,completed_left,ground_duality]

theorem completed_boost (r : ℝ) :
    boostAt (completedGround hμ hR).vacuum ((completedGround hμ hR).net.cut 0) r =
      boostUnitary R 0 (Real.log r) := by
  rw [completed_right]
  exact ground_boost hμ hR r

theorem completed_mirror :
    mirror (completedGround hμ hR).base = wedgeConjugation R := by
  have he {A B : VonNeumannAlgebra (space R)} (ha : StandardAt A (GNS.vacuum R))
      (hb : StandardAt B (GNS.vacuum R)) (hab : A = B) : mirror ha = mirror hb := by
    subst B
    rfl
  exact (he (completedGround hμ hR).base (ground hμ hR).base
    (completed_right hμ hR)).trans (ground_mirror hμ hR)

end UniqueCFT.GNS.Spectrum
end
