module

public import UniqueCFT.Conformal.Domain.LocalAlgebra
public import UniqueCFT.Conformal.Diamond.GNSLocal

/-! A concrete criterion for the domain part of the diamond argument.
All translations and word vectors here are the ones built from the input
Wightman family. The energy bound, differentiability of every partial
word, and approximation in the joint graph are conclusions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D Filter

variable {R : WightmanFamily 2} {S : Heat (GNS.timeGroup R time)}
    {F : RealTest → GNS.space R → GNS.space R}
    {N : ℝ → LocalAlgebra (GNS.vacuum R)}

/-- The magnetic realization and local bounded approximants. Each test
and each word is allowed its own threshold radius. -/
structure LocalInput (S : Heat (GNS.timeGroup R time))
    (F : RealTest → GNS.space R → GNS.space R)
    (N : ℝ → LocalAlgebra (GNS.vacuum R)) : Prop where
  field : ∀ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) →
    ∃ A : TestField S f (F f), ∀ᶠ r in atTop, (N r).Affiliated A.val.domain (F f)
  localized : ∀ v : List RealTest, (∀ f ∈ v, HasCompactSupport (f : Point 2 → ℝ)) →
    ∀ᶠ r in atTop, (N r).LocalApprox S (GNS.vector R v)

namespace LocalInput

variable (h : LocalInput S F N)

def magnetic (h : LocalInput S F N) (f : RealTest) (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    TestField S f (F f) := (h.field f hf).choose

theorem affiliated (f : RealTest) (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    ∀ᶠ r in atTop, (N r).Affiliated (h.magnetic f hf).val.domain (F f) :=
  (h.field f hf).choose_spec

include h in
theorem graph (v : List RealTest) (hv : ∀ f ∈ v, HasCompactSupport (f : Point 2 → ℝ)) :
    ∀ᶠ r in atTop, (N r).action.DifferentiableVector (GNS.vector R v) ∧
      (N r).action.GraphApprox (energy (GNS.timeGroup R time))
        (GNS.timeGroup R time).generatorDomain (GNS.vector R v) :=
  (h.localized v hv).mono fun r hr =>
    (N r).graph (GNS.timeGroup_vacuum R time) (GNS.vector_smooth R time v) hr

include h in
theorem gnsDomain :
    GNSDomain R (completeField R F) (fun r => (N r).action)
      (energy (GNS.timeGroup R time)) (GNS.timeGroup R time).generatorDomain where
  acts := acts_completeField h.magnetic
  vacuum := Eventually.of_forall fun r => (N r).vacuum
  group := Eventually.of_forall fun r => (N r).group
  energy f hf := by
    rw [completeField_compact hf]
    exact (h.magnetic f hf).energy_bound
  field f hf := by
    rw [completeField_compact hf]
    filter_upwards [h.affiliated f hf] with r hr
    have hΩ : GNS.vacuum R ∈ (h.magnetic f hf).val.domain :=
      (h.magnetic f hf).domain_mem (GNS.vector_mem_generatorDomain R time [])
    exact ⟨(N r).commutes_of_affiliated hΩ hr,
      (N r).symmetric_of_affiliated hΩ hr (h.magnetic f hf).val.symmetric⟩
  graph v hv := (h.graph v hv).mono fun _ hr => hr.2

include h in
theorem gnsLocal {Δ : ℝ}
    (hp : ∃ (p : Profile) (u : ℝ → Window (GNS.space R)), ProfileOrbit R p u Δ ∧
      ∀ᶠ r in atTop, ∃ c : ℝ, WindowInput u Δ (N r).action r c) :
    GNSLocal R Δ (completeField R F) (fun r => (N r).action) :=
  ⟨h.gnsDomain, hp⟩

end LocalInput
end UniqueCFT.Diamond.Domain
end
