module

public import UniqueCFT.Conformal.Sector.Limit
public import UniqueCFT.Geometry.Sector.Descend

/-! Order continuity from above for the profile, or from inside for
its open cone. The same two logarithmic integrals bound all stages. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sector

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Logarithm
open Geometry.Wedge Geometry.Sector Filter MeasureTheory Set
open scoped InnerProductSpace Topology Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω ξ : H} {M N P Q : VonNeumannAlgebra H} {G : Ground H} {F F' : Profile}

variable {c d : ℝ}

theorem admits_band (h₀ : Admits G ξ (const c)) (h₁ : Admits G ξ (const d))
    (hf : Level.Band c d F) : Admits G ξ F :=
  h₀.between h₁ (fun y => (hf.bounds y).1) (fun y => (hf.bounds y).2)

theorem reading_descend (h₀ : Admits G ξ (const c)) (h₁ : Admits G ξ (const d))
    {V : ℕ → Profile} (hv : ∀ n, Level.Band c d (V n)) (hf : Level.Band c d F)
    (ha : Antitone V) (hl : ∀ y, Tendsto (fun n => V n y) atTop (𝓝 (F y))) :
    Tendsto (fun n => reading G ξ (V n)) atTop (𝓝 (reading G ξ F)) := by
  have hi : LocalLower G.net (cone F) (fun n => G.net.alg (cone (V n))) atTop := by
    intro p hp
    obtain ⟨n,hn⟩ := exists_descend hv ha hl hp
    exact ⟨_,isOpen_cone _,hn,(eventually_ge_atTop n).mono fun _ he =>
      G.net.mono (cone_anti (ha he))⟩
  refine Regular.tendsto_up (admits_band h₀ h₁ hf) h₁ (hi.core (isOpen_cone _))
    (.of_forall fun n => G.net.mono (cone_anti (show V n ≤ const d from
      fun y => ((hv n).bounds y).2))) (.of_forall fun n => ?_)
  apply G.net.mono
  apply cone_anti
  exact fun y => le_of_tendsto (hl y) ((eventually_ge_atTop n).mono fun _ he => ha he y)

end UniqueCFT.Entropy.Sector
end
