module

public import UniqueCFT.Conformal.Pressure.Side
public import UniqueCFT.Entropy.Pulse.NotchTransport

/-! A change of algebra coordinates on a physical opening. Unitary
and antiunitary frames give the same transport laws. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Wedge PulseWord.Algebra Pressure UniqueCFT.Modular.Inclusion Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {f g : Point → Point} {P Q : VonNeumannAlgebra H}

structure LensMap (G : Ground H) (f : Point → Point) extends FeeFrame G.vacuum where
  map_injective : Function.Injective map
  map_surjective : Function.Surjective map
  map_join : ∀ P Q, map (join P Q) = join (map P) (map Q)
  map_commutant : ∀ P, map P.commutant = (map P).commutant
  map_alg : ∀ U, IsOpen U → map (G.net.alg U) = G.net.alg (f '' U)
  map_test : ∀ X, (spatialGain G.vacuum).test X → (spatialGain G.vacuum).test (map X)
  test_of_map : ∀ X, (spatialGain G.vacuum).test (map X) → (spatialGain G.vacuum).test X

namespace LensMap

variable (F : LensMap G f)

theorem map_cap (P Q : VonNeumannAlgebra H) :
    F.map (cap P Q) = cap (F.map P) (F.map Q) := by
  rw [cap,F.map_commutant,F.map_join]
  rfl

theorem map_le : F.map P ≤ F.map Q ↔ P ≤ Q := by
  have he (P Q : VonNeumannAlgebra H) : P ≤ Q ↔ join P Q = Q :=
    ⟨fun h => le_antisymm (join_le.mpr ⟨h,le_rfl⟩) (le_join_right _ _),
      fun h => (le_join_left _ _).trans_eq h⟩
  rw [he,he P Q,← F.map_join,F.map_injective.eq_iff]

theorem map_mono : Monotone F.map := fun _ _ h => F.map_le.mpr h

theorem map_apart : Apart (F.map P) (F.map Q) ↔ Apart P Q := by
  rw [Apart,← F.map_commutant,F.map_le]
  rfl

def unitary (G : Ground H) (hΩ : ‖G.vacuum‖ = 1)
    (m : Motion H) (hm : m G.vacuum = G.vacuum)
    (ha : ∀ U, IsOpen U → conjugate m (G.net.alg U) = G.net.alg (f '' U)) : LensMap G f where
  map := conjugate m
  preserve := chargeAt_fixed m hΩ hm
  map_injective := Function.LeftInverse.injective (g := conjugate m⁻¹) (conjugate_inv m)
  map_surjective P := ⟨conjugate m⁻¹ P,by rw [← conjugate_mul,mul_inv_cancel,conjugate_one]⟩
  map_join := conjugate_join m
  map_commutant P := (conjugate_commutant m P).symm
  map_alg := ha
  map_test _ hx := by simpa only [hm] using spatial_test_conjugate m hx
  test_of_map _ hx := by
    have he : m⁻¹ G.vacuum = G.vacuum :=
      (congrArg (m⁻¹ : Motion H) hm).symm.trans (m.symm_apply_apply _)
    simpa only [he,conjugate_inv] using spatial_test_conjugate m⁻¹ hx

def mirror (G : Ground H) (hΩ : ‖G.vacuum‖ = 1) (J : Reflection G.net G.vacuum) :
    LensMap G reflect where
  map := J.J.image
  preserve P Q X := by simpa only [J.fixes] using J.J.charge_eq hΩ P Q X
  map_injective := Function.LeftInverse.injective (g := J.J.image) J.J.image_twice
  map_surjective P := ⟨J.J.image P,J.J.image_twice P⟩
  map_join := J.J.image_join
  map_commutant := J.J.image_commutant
  map_alg := J.image
  map_test _ hx := by simpa only [J.fixes] using J.J.spatial_test_image hx
  test_of_map _ hx := by simpa only [J.fixes,J.J.image_twice] using J.J.spatial_test_image hx

def comp (E : LensMap G g) (ho : IsOpenMap g) : LensMap G (f ∘ g) where
  map X := F.map (E.map X)
  preserve P Q X := (F.preserve _ _ _).trans (E.preserve P Q X)
  map_injective := F.map_injective.comp E.map_injective
  map_surjective := F.map_surjective.comp E.map_surjective
  map_join P Q := by rw [E.map_join,F.map_join]
  map_commutant P := by rw [E.map_commutant,F.map_commutant]
  map_alg U hu := by rw [E.map_alg U hu,F.map_alg _ (ho U hu),image_comp]
  map_test X hx := F.map_test _ (E.map_test X hx)
  test_of_map X hx := E.test_of_map X (F.test_of_map _ hx)

def change (he : f = g) : LensMap G g where
  toFeeFrame := F.toFeeFrame
  map_injective := F.map_injective
  map_surjective := F.map_surjective
  map_join := F.map_join
  map_commutant := F.map_commutant
  map_alg U hu := by rw [← he]; exact F.map_alg U hu
  map_test := F.map_test
  test_of_map := F.test_of_map

end LensMap

end UniqueCFT.Entropy.Pulse.Variation
end
