module

public import UniqueCFT.Conformal.Modular.Bisognano.Identity
public import UniqueCFT.Conformal.Spectrum.Locality
public import UniqueCFT.Conformal.Spectrum.Translation
public import UniqueCFT.Conformal.Domain.TraceActual

/-!
# The ordinary magnetic wedge of every Ising tangent

The local net, spectrum, cyclicity, boost and geometric antiunitary
refer to the same reconstructed family. Strong locality follows from
the heat estimates of the tangent, before any uniqueness or dilation
hypothesis.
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

theorem reconstruction_pair (hR : IsWightmanReconstruction μ R) :
    ∃ E : Euclidean 2, Pair E R := by
  obtain ⟨_,E,hE,hpair,_⟩ := hR
  obtain ⟨_,_,_,_,hg⟩ := hE
  exact ⟨E,hg,hpair⟩

include hμ hR in
theorem opposite_le : left R ≤ (right R).commutant :=
  (Edge.locality (regularFields hμ hR)).opposite_le 0

/-- The actual strongly local net on physical null coordinates. -/
def ground : Ground (GNS.space R) where
  net := Edge.net R (essentialFields hμ hR)
  vacuum := GNS.vacuum R
  cyclic := by
    obtain ⟨E,h⟩ := reconstruction_pair hR
    exact fun _ ho hn => magnetic_cyclic h ho hn
  locality := Edge.locality (regularFields hμ hR)

theorem ground_alg (O : Set Wedge.Point) : (ground hμ hR).net.alg O = magnetic R O := rfl

theorem ground_cut (f : Wedge.Profile) :
    (ground hμ hR).net.cut f = magnetic R (Wedge.region f) := rfl

theorem ground_covariant :
    (Diamond.wedgeTranslation R).Covariant (ground hμ hR).net.alg :=
  Edge.covariant R (essentialFields hμ hR)

/-- Vacuum modular conjugation is exactly the physical reflection. -/
theorem ground_mirror :
    mirror (ground hμ hR).base = wedgeConjugation R := by
  obtain ⟨E,h⟩ := reconstruction_pair hR
  exact wedge_mirror h (opposite_le hμ hR)

theorem ground_boost (r : ℝ) :
    boostAt (ground hμ hR).vacuum ((ground hμ hR).net.cut 0) r =
      boostUnitary R 0 (Real.log r) := by
  obtain ⟨E,h⟩ := reconstruction_pair hR
  exact boost_eq h (opposite_le hμ hR) r

include hμ hR in
theorem magnetic_wedge_duality : (right R).commutant = left R := by
  obtain ⟨E,h⟩ := reconstruction_pair hR
  exact wedge_duality h (opposite_le hμ hR)

theorem ground_duality : ((ground hμ hR).net.cut 0).commutant =
    (ground hμ hR).net.alg (Wedge.opposite 0) := magnetic_wedge_duality hμ hR

theorem ground_boost_image {r : ℝ} (hr : 0 < r) (O : Set Wedge.Point) :
    Wedge.conjugate (boostAt (ground hμ hR).vacuum ((ground hμ hR).net.cut 0) r)
      ((ground hμ hR).net.alg O) = (ground hμ hR).net.alg (Wedge.boost r '' O) := by
  obtain ⟨E,h⟩ := reconstruction_pair hR
  exact boost_image h (opposite_le hμ hR) hr O

theorem ground_mirror_image (O : Set Wedge.Point) :
    (mirror (ground hμ hR).base).image ((ground hμ hR).net.alg O) =
      (ground hμ hR).net.alg (Wedge.reflect ⁻¹' O) := by
  rw [ground_mirror]
  exact Edge.localAlg_mirror R O

end UniqueCFT.Modular.Bisognano
end
