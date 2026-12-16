module

public import UniqueCFT.Conformal.Sector.Transfer.Corners
public import UniqueCFT.Geometry.Sector.Transfer.Tail
public import UniqueCFT.Geometry.Sector.Transfer.Invert
import Mathlib.Tactic.Linarith

/-! Moving a compact angular perturbation from a genuine diamond to a
bounded tent. The second disk is a different reference roof for the
same four regions. All logarithmic moments are taken in the original
physical frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sector

open Geometry.Sector Geometry.Sector.Transfer Geometry.Wedge
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Sector
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {ξ : E}

/-- Removing the height ceiling on a bounded continuous profile. -/
def Removes (G : Ground E) : Prop :=
  ∀ {F : Profile} {b : ℝ}, 0 < b → F ∈ Level.bounded →
    G.net.alg (sector F b) = G.net.alg (cone F)

private theorem regular_band (p : Panel)
    (hq : Admits G ξ p.Q) (hc : Admits G ξ (const p.c)) {V : Set Geometry.Wedge.Point}
    (h : cone p.Q ⊆ V ∧ V ⊆ cone (const p.c)) :
    Regular G.vacuum ξ (G.net.alg V) :=
  Regular.between hq hc (G.net.mono h.1) (G.net.mono h.2)

theorem two_sides (h : AllCorners G) (p : Panel)
    (hq : Admits G ξ p.Q) (hc : Admits G ξ (const p.c)) :
    reading G ξ p.both + reading G ξ p.Q =
      reading G ξ (p.Q - p.change) + reading G ξ (p.Q - p.other.change) := by
  have hu := p.tent_le_pair.trans p.pair_le_Q
  have hv := p.other.tent_le_pair.trans p.other.pair_le_Q
  have he := h.scalar p.hc p.ht p.both_corners
    (regular_band p hq hc (p.band_of_le p.both_lower p.both_upper))
    (regular_band p hq hc (p.band_of_le (p.lower_change hu) (p.change_le _)))
    (regular_band p hq hc (p.band_of_le (p.other.lower_change hv) (p.other.change_le _)))
    (regular_band p hq hc (p.band_of_le (p.lower hu) le_rfl))
  have ht : sector (p.Q - p.other.change) p.t⁻¹ = cone (p.Q - p.other.change) :=
    p.other.sector_Q_change
  unfold truncated at he
  rw [p.sector_both,p.sector_Q,p.sector_Q_change,ht] at he
  exact he

private theorem flatten (h : AllCorners G) (hr : Removes G) (p : Panel)
    (hq : Admits G ξ p.Q) (hc : Admits G ξ (const p.c)) :
    reading G ξ (p.pair - p.change) - reading G ξ p.pair =
      reading G ξ (p.tent - p.change) - reading G ξ p.tent := by
  have hm := regular_band p hq hc p.band_half_change
  have hn := regular_band p hq hc p.band_half
  have h₁ := h.scalar p.hc p.ht p.first hm
    (regular_band p hq hc (p.band_of_le (p.lower_change p.tent_le_pair)
      ((p.change_le _).trans p.pair_le_Q))) hn
    (regular_band p hq hc (p.band_of_le (p.lower p.tent_le_pair) p.pair_le_Q))
  have h₂ := h.scalar p.hc p.ht p.second (regular_band p hq hc p.band_tent_change)
    hm (regular_band p hq hc p.band_tent) hn
  unfold truncated at h₁ h₂
  rw [p.sector_pair_change,p.sector_pair] at h₁
  rw [hr (inv_pos.mpr p.ht) p.bounded_tent_change,
    hr (inv_pos.mpr p.ht) p.bounded_tent] at h₂
  unfold reading
  linarith only [h₁,h₂]

variable {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {hμ : IsSubsequentialScalingLimit ν q a μ}
    {hR : IsWightmanReconstruction μ R}

/-- Three four-corner identities, one in the reciprocal angular chart
and two with the original common height cutoff. -/
theorem two_disk_gain (h : AllCorners (completedGround hμ hR))
    (hr : Removes (completedGround hμ hR)) (p : Panel) {x : GNS.space R}
    (hq : Admits (completedGround hμ hR) x p.Q)
    (hc : Admits (completedGround hμ hR) x (const p.c)) :
    let H := reading (completedGround hμ hR) x
    H (p.Q - p.change) - H p.Q = H (p.tent - p.change) - H p.tent := by
  obtain ⟨_,_,_,_,_,_,_,ha,hb,fa,fb,fc,fd,k,ea,eb,ec,ed⟩ := p.swap
  have he := h.frame ha hb k fa fb fc fd ea eb ec ed
    (hc.between hq (p.lower_change p.tent_le_pair) ((p.change_le _).trans p.pair_le_Q))
    (hc.between hq (p.lower_change (p.tent_le_pair.trans p.pair_le_Q)) (p.change_le _))
    (hc.between hq (p.lower p.tent_le_pair) p.pair_le_Q) hq
  dsimp only
  rw [← flatten h hr p hq hc]
  linarith only [he]

end UniqueCFT.Entropy.Sector
end
