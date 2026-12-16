module

public import UniqueCFT.Conformal.Diamond.LocalPair
public import UniqueCFT.Conformal.Domain.LocalAlgebra

/-! Local bounded approximation for arbitrary finite field products.
Move one symmetric factor at a time through a bounded commutant test.
The resulting weak adjoint pair is on the Tomita graph. No closedness,
affiliation or spectral truncation of the unbounded product is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D Filter
open scoped Topology InnerProductSpace

variable {R : WightmanFamily 2} {S : Domain.Heat (GNS.timeGroup R time)}
    {F : RealTest → GNS.space R → GNS.space R}
    {N : ℝ → Domain.LocalAlgebra (GNS.vacuum R)}

/-- Only the individual compact test fields are required to admit
closed symmetric affiliated realizations. -/
def MagneticInput (S : Domain.Heat (GNS.timeGroup R time))
    (F : RealTest → GNS.space R → GNS.space R)
    (N : ℝ → Domain.LocalAlgebra (GNS.vacuum R)) : Prop :=
  ∀ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) →
    ∃ A : Domain.TestField S f (F f), ∀ᶠ r in atTop, (N r).Affiliated A.val.domain (F f)

namespace MagneticInput

variable (h : MagneticInput S F N)
include h

private theorem move_letter (f : RealTest) (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    ∀ᶠ r in atTop, ∀ B ∈ (N r).algebra.commutant, ∀ u v : List RealTest,
      ⟪B (GNS.vector R v), GNS.vector R (f :: u)⟫_ℂ =
        ⟪B (GNS.vector R (f :: v)), GNS.vector R u⟫_ℂ := by
  obtain ⟨A, hA⟩ := h f hf
  filter_upwards [hA] with r hr
  intro B hB u v
  have hu := A.domain_mem (GNS.vector_mem_generatorDomain R time u)
  have hv := A.domain_mem (GNS.vector_mem_generatorDomain R time v)
  obtain ⟨hb, he⟩ := hr B hB _ hv
  have ht := A.val.symmetric _ hb _ hu
  rw [he, A.acts, A.acts] at ht
  exact ht

theorem move_word (u : List RealTest)
    (hu : ∀ f ∈ u, HasCompactSupport (f : Point 2 → ℝ)) :
    ∀ᶠ r in atTop, ∀ B ∈ (N r).algebra.commutant, ∀ v : List RealTest,
      ⟪B (GNS.vector R v), GNS.vector R u⟫_ℂ =
        ⟪B (GNS.vector R (u.reverse ++ v)), GNS.vacuum R⟫_ℂ := by
  induction u with
  | nil => exact Eventually.of_forall fun _ _ _ _ => rfl
  | cons f u ih =>
    filter_upwards [h.move_letter f (hu f List.mem_cons_self),
        ih (fun g hg => hu g (List.mem_cons_of_mem f hg))] with r hf h'
    intro B hB v
    rw [hf B hB u v, h' B hB (f :: v), List.reverse_cons, List.append_assoc,
      List.singleton_append]

theorem boundedWord (u : List RealTest)
    (hu : ∀ f ∈ u, HasCompactSupport (f : Point 2 → ℝ)) :
    ∀ᶠ r in atTop, ∃ A : ℕ → GNS.space R →L[ℂ] GNS.space R,
      (∀ j, A j ∈ (N r).algebra) ∧
      Tendsto (fun j => A j (GNS.vacuum R)) atTop (𝓝 (GNS.vector R u)) ∧
      Tendsto (fun j => star (A j) (GNS.vacuum R)) atTop (𝓝 (GNS.vector R u.reverse)) := by
  filter_upwards [h.move_word u hu] with r hr
  apply bounded_of_local_pair (N r).cyclic (N r).dual
  intro B hB hs
  have he := hr B hB []
  rw [List.append_nil, ← ContinuousLinearMap.adjoint_inner_right B (GNS.vector R u.reverse) (GNS.vacuum R),
    ← ContinuousLinearMap.star_eq_adjoint, hs.star_eq] at he
  exact he

end MagneticInput
end UniqueCFT.Diamond
end
