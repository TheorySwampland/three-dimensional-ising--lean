module

public import UniqueCFT.Conformal.Sector.Descend
public import UniqueCFT.Conformal.Sector.Fill
public import UniqueCFT.Conformal.Sector.Propagation
public import UniqueCFT.Conformal.Sector.Transfer.Panel
public import UniqueCFT.Geometry.Sector.Inward
import Mathlib.Tactic.Positivity

/-! Bounded-profile valuation laws on the completed magnetic net.
All logarithmic domain assumptions concern constant truncated cones.
The two directions of the separated-change argument use the same
physical four-corner identity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sector

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Logarithm
open Geometry.Wedge Geometry.Sector Filter MeasureTheory Set
open scoped InnerProductSpace Topology Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω ξ : H} {M N P Q : VonNeumannAlgebra H} {G : Ground H} {F F' : Profile}

open UniqueCFT.Modular.Sector
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum

theorem removes (hp : Pulse.Propagates G.net) (hr : Rays G) : Removes G := by
  rintro F b hb ⟨_,c,d,_,hf⟩
  exact sector_eq_cone hp hr hb ⟨d,fun y => (hf y).2⟩

theorem inward_split (h : AllCorners G) (hr : Removes G)
    (ha : ∀ c : ℝ, 0 < c → Admits G ξ (const c))
    {c d z η : ℝ} (hc : 0 < c) (he : 0 < η) (hf : Level.Band c d F)
    (hg : Level.Band c d F') (hF : Continuous F) (hG : Continuous F')
    (hₗ : ∀ y, z-η ≤ y → F y = c) (hᵣ : ∀ y, y ≤ z+η → F' y = c) :
    reading G ξ F + reading G ξ F' = reading G ξ (F ⊔ F') + reading G ξ (const c) := by
  have hd := hc.trans_le ((hf.bounds z).1.trans (hf.bounds z).2)
  have ht : 0 < d/η^2 := by positivity
  have hb : 0 < (d/η^2)⁻¹ := inv_pos.mpr ht
  have h₀ := hr hb (F := const c) ⟨continuous_const,c,c,hc,fun _ => ⟨le_rfl,le_rfl⟩⟩
  have h₁ := hr hb (F := F) ⟨hF,c,d,hc,hf.bounds⟩
  have h₂ := hr hb (F := F') ⟨hG,c,d,hc,hg.bounds⟩
  have h₃ := hr hb (F := F ⊔ F') ⟨hF.sup hG,c,d,hc,(hf.sup hg).bounds⟩
  have hm : Regular G.vacuum ξ (G.net.alg (sector (F ⊔ F') (d/η^2)⁻¹)) := by
    rw [h₃]; exact admits_band (ha _ hc) (ha _ hd) (hf.sup hg)
  have ht' := h.scalar hc ht (z := z) (.inl (inward_corners hc he hf hg hF hG hₗ hᵣ)) hm
    (by rw [h₂]; exact admits_band (ha _ hc) (ha _ hd) hg)
    (by rw [h₁]; exact admits_band (ha _ hc) (ha _ hd) hf)
    (by rw [h₀]; exact ha _ hc)
  unfold truncated at ht'
  rw [h₀,h₁,h₂,h₃,add_comm (value _ _ (G.net.alg (cone F')))] at ht'
  exact ht'.symm

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

theorem laws {ξ : GNS.space R} (h : AllCorners (completedGround hμ hR))
    (hr : Removes (completedGround hμ hR))
    (ha : ∀ c : ℝ, 0 < c → Admits (completedGround hμ hR) ξ (const c)) :
    Level.Laws (reading (completedGround hμ hR) ξ) := by
  have hd {c d : ℝ} {A : ℕ → Profile} {B : Profile} (hc : 0 < c)
      (hf : ∀ n, Level.Band c d (A n)) (hg : Level.Band c d B)
      (hm : Antitone A) (ht : ∀ y, Tendsto (fun n => A n y) atTop (𝓝 (B y))) :=
    reading_descend (ha _ hc) (ha _ (hc.trans_le ((hg.bounds 0).1.trans (hg.bounds 0).2)))
      hf hg hm ht
  refine ⟨?_,?_,?_,@hd⟩
  · intro c d F F' hc hf hg he
    have hu := ha _ (hc.trans_le ((hf.bounds 0).1.trans (hf.bounds 0).2))
    exact (admits_band (ha _ hc) hu hf).anti (admits_band (ha _ hc) hu hg) he
  · intro c d z η F F' hc he hf hg hₗ hᵣ
    exact Level.split_of_continuous (@hd) (inward_split h hr ha) hc he hf hg hₗ hᵣ
  · intro c d F ε Z hc hcd hB _ he hF
    have ht := hc.trans hcd
    exact fill_reading hμ hR hc (by intro _ hε _ _ _ _ h' _ hr'; exact h hε ht h' hr')
      (ha _ hc) (ha _ ht) Z hcd.le hB he hF

end UniqueCFT.Entropy.Sector
end
