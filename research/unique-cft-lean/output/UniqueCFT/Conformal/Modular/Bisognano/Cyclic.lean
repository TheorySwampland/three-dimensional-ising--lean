module

public import UniqueCFT.Field.Ordered.LocalTotal
public import UniqueCFT.Conformal.Spectrum.Net
public import UniqueCFT.Entropy.WordTransport
import UniqueCFT.Conformal.FiniteChain.SupportSpace

/-! Reeh–Schlieder for the bounded magnetic net.
Every bounded operator in the commutant moves through the localized
polynomial vectors. Applying this to the support projection of the
vacuum proves cyclicity without a local affiliation hypothesis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Bisognano

open QFTInfra.Foundation QFTInfra.WightmanAxiom GNS.Spectrum GNS.Spectrum.Wick
open Entropy.PulseWord.Algebra Entropy.PulseWord.Algebra.FiniteChain
open scoped ComplexInnerProductSpace

variable {E : Euclidean 2} {R : WightmanFamily 2} (h : Pair E R) {O : Set (Point 2)}

include h in
theorem commutant_fix (ho : IsOpen O) (hn : O.Nonempty)
    {P : GNS.space R →L[ℂ] GNS.space R} (hp : P ∈ (Edge.localAlg R O).commutant)
    (hΩ : star P (GNS.vacuum R) = GNS.vacuum R) (x : GNS.space R) :
    P x = x := by
  refine (Wick.total_words R).induction (P := fun y => P y = y)
    (isClosed_eq P.continuous continuous_id) (fun v => ?_) (map_zero P)
    (fun _ _ ha hb => by rw [map_add, ha, hb]) (fun _ _ ha => by rw [map_smul, ha]) x
  apply sub_eq_zero.mp
  apply h.zero_of_local_orthogonal ho hn
  intro w hw
  have hs : ∀ f ∈ w, Edge.Supported O f := hw
  have he := Edge.move_word R (one_mem (Edge.localAlg R O).commutant) hs v
  change ⟪GNS.vector R v, GNS.vector R w⟫ =
    ⟪GNS.vector R (w.reverse ++ v), GNS.vacuum R⟫ at he
  rw [inner_sub_left, Edge.move_word R hp hs v, ← ContinuousLinearMap.adjoint_inner_right P,
    ← ContinuousLinearMap.star_eq_adjoint, hΩ, he, sub_self]

include h in
theorem cyclic_localAlg (ho : IsOpen O) (hn : O.Nonempty) :
    Cyclic (Edge.localAlg R O) (GNS.vacuum R) := by
  let M := Edge.localAlg R O
  let Ω := GNS.vacuum R
  let P := Support.projection M.commutant Ω
  have hp : P ∈ M.commutant := Support.projection_mem _ _
  have hΩ : star P Ω = Ω := by
    rw [show star P = P from Support.projection_star _ _]
    exact Support.projection_fixed _ _ (Support.home _ _)
  intro x
  have hx : P x ∈ Support.orbit M.commutant.commutant Ω :=
    Submodule.starProjection_apply_mem _ _
  rw [VonNeumannAlgebra.commutant_commutant, commutant_fix h ho hn hp hΩ x] at hx
  exact hx

end UniqueCFT.Modular.Bisognano
end
