module

public import UniqueCFT.Geometry.Pulse.RailSwap
public import UniqueCFT.Entropy.Pulse.Notch
public import UniqueCFT.Entropy.Pulse.NotchTransport

/-! A notch on the second rail is the affine reflection of a notch
on the first rail for the exchanged profiles. Its finite cost follows
from the antiunitary and unitary transport laws. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Capped

open Geometry Geometry.Pulse Geometry.Wedge PulseWord PulseWord.Algebra Set
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {a L : ℝ} {i j : Rails a L}

theorem open_reflected {U : Set Point} (ho : IsOpen U) : IsOpen (reflect '' U) := by
  have he : reflect '' U = reflect ⁻¹' U := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      rwa [mem_preimage,reflect_twice]
    · exact fun hp => ⟨_,hp,reflect_twice _⟩
  rw [he]
  exact ho.preimage continuous_reflect

variable (hJ : Reflection N Ω) (u : Motion H)
    (hm : ∀ S, IsOpen S → conjugate u (N.alg S) = N.alg ((fun p => p + (a,0,a)) '' S))

def switched (M : VonNeumannAlgebra H) := conjugate u (hJ.J.image M)

theorem switched_mono : Monotone (switched hJ u) :=
  fun _ _ h => conjugate_mono u (hJ.J.image_mono h)

theorem switched_join (P Q : VonNeumannAlgebra H) :
    switched hJ u (join P Q) = join (switched hJ u P) (switched hJ u Q) := by
  rw [switched,hJ.J.image_join,conjugate_join]
  rfl

theorem switched_commutant (P : VonNeumannAlgebra H) :
    switched hJ u P.commutant = (switched hJ u P).commutant := by
  rw [switched,hJ.J.image_commutant,← conjugate_commutant]
  rfl

include hm in
theorem switched_alg {S : Set Point} (ho : IsOpen S) :
    switched hJ u (N.alg S) = N.alg (switchRails a '' S) := by
  rw [switched,hJ.image S ho,hm _ (open_reflected ho),image_image]
  exact congrArg N.alg (congrArg (fun f => f '' S) (funext (switch_eq a)).symm)

/-- Apply the affine exchange to all regions and operator relations
in a notch. This only uses covariance on open sets. -/
def Notch.swap (n : Notch N Ω i.swap j.swap true) (hΩ : ‖Ω‖ = 1) (hJ : Reflection N Ω)
    (u : Motion H) (hu : u Ω = Ω)
    (hm : ∀ S, IsOpen S → conjugate u (N.alg S) = N.alg ((fun p => p + (a,0,a)) '' S)) :
    Notch N Ω i j false := by
  have he (k : Rails a L) : switched hJ u (moving N k.swap true) = moving N k false := by
    change switched hJ u (N.alg k.swap.upper) = N.alg k.lower
    rw [switched_alg hJ u hm k.swap.open_upper,k.switch_upper]
  have hc := switched_alg hJ u hm n.core_open
  have hd := switched_alg hJ u hm n.hole_open
  refine {
    core := switchRails a '' n.core
    hole := switchRails a '' n.hole
    rest := switchRails a '' n.rest
    core_open := switch_open _ n.core_open
    core_nonempty := n.core_nonempty.image _
    hole_open := switch_open _ n.hole_open
    hole_nonempty := n.hole_nonempty.image _
    rest_open := switch_open _ n.rest_open
    core_le := image_mono n.core_le
    hole_le := (image_mono n.hole_le).trans_eq i.switch_capped
    inside := (image_mono n.inside).trans_eq j.switch_capped
    separate := ?_
    split := ?_
    rejoin := ?_
    test := ?_
    cover := ?_
    finite := ?_ }
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    exact (switch_spacelike a _ _).mpr (n.separate p hp q hq)
  · have hs := switched_mono hJ u n.split
    rwa [switched_alg hJ u hm i.swap.open_capped, i.switch_capped,
      switched_alg hJ u hm (n.rest_open.union n.hole_open), image_union] at hs
  · obtain ⟨T,ht,hk⟩ := n.rejoin
    rw [← hd,← hc]
    refine ⟨switched hJ u T,(hJ.J.image_apart ht).conjugate u,?_⟩
    rw [← switched_join,hk,switched_commutant]
  · have ht := spatial_test_conjugate u (hJ.J.spatial_test_image n.test)
    rw [hJ.fixes,hu] at ht
    rw [← hd]
    exact ht
  · have ht := switched_mono hJ u n.cover
    rwa [he,switched_join,he,hd] at ht
  · have hh (A B X : VonNeumannAlgebra H) :
        chargeAt Ω (switched hJ u A) (switched hJ u B) (switched hJ u X) = chargeAt Ω A B X := by
      have hv := hJ.J.charge_eq hΩ A B X
      rw [hJ.fixes] at hv
      have hw := chargeAt_conjugate u hΩ (hJ.J.image A) (hJ.J.image B) (hJ.J.image X)
      rw [hu] at hw
      exact hw.trans hv
    rw [← he i, ← hc, ← hd, Algebra.cap, ← switched_join, ← switched_commutant, hh]
    exact n.finite

end UniqueCFT.Entropy.Pulse.Capped
end
