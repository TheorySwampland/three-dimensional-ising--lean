module

public import UniqueCFT.Conformal.Cap.Heated
public import UniqueCFT.Conformal.Cap.Represents

/-! Both choices of the endpoint admit every positive constant cap
and hence every profile sandwiched between two such caps. The input
radius need not be small compared with the size of the requested cap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Geometry.Wedge GNS.Spectrum Diamond.Future Entropy.Sector Set

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)
    {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : τ ∈ Ioc (0:ℝ) 1)
    {A : GNS.space R →L[ℂ] GNS.space R} (hA : A ∈ completed hμ hR (-ρ) (2*ρ))

include hρ hτ hA

theorem admits_constant (T c : ℝ) (hc : 0 < c) :
    let ξ := (timeHeat R).T τ (A (GNS.vacuum R))
    Admits (completedGround hμ hR) (shiftVector R T ξ) (const c) ∧
      Admits (completedGround hμ hR) (pastVector R T ξ) (const c) := by
  obtain ⟨_,hs,_,hB,hf⟩ := shift_represents hμ hR hρ hτ hA T
  obtain ⟨_,hp,_,hC,hg⟩ := past_represents hμ hR hρ hτ hA T
  dsimp only
  rw [hf,hg]
  exact ⟨admits_const_heated hμ hR hs hτ hB hc,admits_const_heated hμ hR hp hτ hC hc⟩

theorem admits_band (T : ℝ) {c d : ℝ} (hc : 0 < c) {F : Profile}
    (hb : ∀ y, F y ∈ Icc c d) :
    let ξ := (timeHeat R).T τ (A (GNS.vacuum R))
    Admits (completedGround hμ hR) (shiftVector R T ξ) F ∧
      Admits (completedGround hμ hR) (pastVector R T ξ) F := by
  have ⟨hl,hl'⟩ := admits_constant hμ hR hρ hτ hA T c hc
  have ⟨hu,hu'⟩ := admits_constant hμ hR hρ hτ hA T d (hc.trans_le ((hb 0).1.trans (hb 0).2))
  exact ⟨hl.between hu (fun y => (hb y).1) (fun y => (hb y).2),
    hl'.between hu' (fun y => (hb y).1) (fun y => (hb y).2)⟩

end UniqueCFT.Cap
end
