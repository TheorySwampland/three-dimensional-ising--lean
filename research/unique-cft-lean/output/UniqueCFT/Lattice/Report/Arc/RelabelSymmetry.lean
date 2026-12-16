module

public import UniqueCFT.Lattice.Report.Arc.RelabelReverse
public import UniqueCFT.Lattice.Report.Null.LeadingEven

/-! Relabeling acts on the deformed quotient and commutes with
its transfer. Only the final involution formulation uses that
the group element chosen for the relabeling has order two. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior.Solved

open QFTModel.Ising3D Null Radial
open scoped Classical TensorProduct

variable {Y A N H : Type} [Fintype Y] [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup N] [Module A N] [AddCommGroup H] [Module A H]
    {B : Base A} {n : ℕ} {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y}
    {T : Reading B n Y} {r : Relabel Y} {ho : Odd n}
    {D : Mode A (A ⊗[ℝ] ↥(localized Y)) N H} {Q : System B D}

theorem quotient_relabel (h : Solved w a q T) (hc : Resampling.RegularEnergy w a q)
    (hq : r.SymmetricRing w q) (ht : T.Equivariant r ho)
    (he : LinearMap.range Q.σ = Resampling.extended B w a q)
    (hR : Q.R = reverse w a q T) :
    (∀ z, r.reading.baseChange A (Q.σ z) ∈ LinearMap.range Q.σ) ∧
      ∀ f, r.reading.baseChange A (Q.R f) = Q.R (r.reading.baseChange A f) := by
  constructor
  · intro z
    rw [he]
    exact hq.preserves hc B _ (he ▸ LinearMap.mem_range_self Q.σ z)
  intro f
  rw [hR]
  exact h.relabel hc hq ht f

theorem quotient_symmetry (h : Solved w a q T) (hc : Resampling.RegularEnergy w a q)
    (hq : r.SymmetricRing w q) (ht : T.Equivariant r ho)
    (he : LinearMap.range Q.σ = Resampling.extended B w a q)
    (hR : Q.R = reverse w a q T) (hi : ∀ f, r.reading (r.reading f) = f) :
    QuotientSymmetry Q (r.reading.baseChange A) := by
  obtain ⟨h₁,h₂⟩ := h.quotient_relabel hc hq ht he hR
  refine ⟨?_,h₁,fun f => by rw [h₂,sub_self]; exact Submodule.zero_mem _⟩
  intro f
  induction f using TensorProduct.inductionOn with
  | tmul c f => rw [LinearMap.baseChange_tmul,LinearMap.baseChange_tmul,hi]
  | add f g hf hg => rw [map_add,map_add,hf,hg]

end UniqueCFT.Report.Arc.Posterior.Solved
end
