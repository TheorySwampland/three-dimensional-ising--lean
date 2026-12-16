module

public import UniqueCFT.Entropy.WordRowIntegral
public import UniqueCFT.Entropy.WordDual
public import UniqueCFT.Entropy.Purification.Information
public import UniqueCFT.Entropy.WordVectorState

/-! Finite-side purification for every commuting partner, including
algebras without any internal approximation hypothesis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F P : VonNeumannAlgebra H} {Ω : H}

theorem Factor.purification (hf : Factor F) (hΩ : ‖Ω‖ = 1) (hpf : Apart P F) :
    mutualInfo Ω F P + mutualInfo Ω F (cap P F) = 2 * factorEntropy Ω F := by
  obtain ⟨n, _, ⟨e⟩⟩ := hf
  obtain ⟨f, hd⟩ := Chart.exists_diagonal_chart Ω e
  exact f.purification_of_rows hΩ hd hpf fun i => (f.row_information hΩ P i).2.2

theorem purifies (hΩ : ‖Ω‖ = 1) : Purifies Ω := by
  intro F hf
  exact ⟨2 * factorEntropy Ω F, fun _ hpf => hf.purification hΩ hpf⟩

/-- Mutual information is continuous in a varying unit vector when the
first algebra is a fixed matrix factor. -/
theorem Factor.mutual_tendsto (hf : Factor F) (hΩ : ‖Ω‖ = 1) (hfp : Apart F P)
    {v : ℕ → H} (hv : Tendsto v atTop (𝓝 Ω)) (hn : ∀ n, ‖v n‖ = 1) :
    Tendsto (fun n => mutualInfo (v n) F P) atTop (𝓝 (mutualInfo Ω F P)) :=
  hf.mutual_tendsto_of_pure hΩ hfp hv hn (fun _ h => hf.purification h hfp.symm)

end UniqueCFT.Entropy.PulseWord.Algebra
end
