module

public import UniqueCFT.Conformal.Sector.Transfer.Angular

/-! The completed-net probe criterion, including heat vectors outside
the smaller diamonds. The two endpoint vectors are allowed to depend
on the time origin, but not on the moving length of the diamond. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sector

open Geometry.Sector Geometry.Wedge Geometry.Cone
open UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Sector
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum Filter Set MeasureTheory Diamond Diamond.Future

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Physical comparisons available at one end of every long interval. -/
def EndReadings (G : Ground E) (ξ : E) (L : ℝ) (S B : ℝ → ℝ) : Prop :=
  (∀ c : ℝ, 0 < c → Admits G ξ (const c)) ∧
  ∀ s : ℝ, L < s → Admits G ξ (vertical s) ∧ reading G ξ (vertical s) = S s ∧
    (∀ θ, Admits G ξ (tilted 0 s θ)) ∧
    CapSide s (B s) (fun ε θ => reading G ξ (tilted ε s θ))

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {x : GNS.space R} {L ρ : ℝ} {hL : 0 ≤ L}
    {S B : ℝ → ℝ}

theorem EndReadings.angles (h : EndReadings (completedGround hμ hR) x L S B)
    (hd : AllCorners (completedGround hμ hR)) (hr : Removes (completedGround hμ hR))
    (hv : ProfileValue Level.bounded (reading (completedGround hμ hR) x))
    (hl : 0 ≤ L) {t : ℝ} (ht : L < t) :
    ∃ H, AngularComparison S t (B t) H := by
  obtain ⟨hq,_,hc,hs⟩ := h.2 t ht
  exact ⟨_,angularComparison hd hr hv (hl.trans_lt ht) hq h.1 hc
    (fun _ hu => (h.2 _ (ht.trans_le hu)).2.1) hs⟩

def PhysicalEnds (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (hL : 0 ≤ L) (ρ : ℝ) : Prop :=
  ∀ t ∈ Ioc (0:ℝ) 1, ∀ A ∈ completed hμ hR (-ρ) (2*ρ),
    let S := lineReading (completedLine hμ hR hL) ((timeHeat R).T t (A (GNS.vacuum R)))
    let G := completedGround hμ hR
    ∃ (b : ℝ) (q : ℝ → ℝ), (∀ T, 0 ≤ q T) ∧ ∀ T, ∃ x y,
      EndReadings G x L (S T) (fun s => b*s - q (T+s)/s) ∧
      EndReadings G y L (fun s => S (T-s) s) (fun s => b*s - q (T-s)/s)

theorem PhysicalEnds.completed (h : PhysicalEnds hμ hR hL ρ) (hρ : 2*ρ ≤ L)
    (hd : DiskLaw (completedGround hμ hR))
    (hr : Removes (completedGround hμ hR))
    (hv : ∀ x, (∀ c : ℝ, 0 < c → Admits (completedGround hμ hR) x (const c)) →
      ProfileValue Level.bounded (reading (completedGround hμ hR) x)) :
    CompletedHeights hμ hR hL ρ := by
  apply ProbeComparison.completed _ hρ
  intro t ht A hA
  obtain ⟨b,q,hq,he⟩ := h t ht A hA
  have hd' : AllCorners (completedGround hμ hR) := allCorners (completedKinematics hμ hR) hd
  refine ⟨b,q,hq,?_,?_⟩
  · intro T s hs
    obtain ⟨x,_,hx,_⟩ := he T
    exact hx.angles hd' hr (hv x hx.1) hL hs
  · intro T s hs
    obtain ⟨_,y,_,hy⟩ := he T
    exact hy.angles hd' hr (hv y hy.1) hL hs

end UniqueCFT.Entropy.Sector
end
