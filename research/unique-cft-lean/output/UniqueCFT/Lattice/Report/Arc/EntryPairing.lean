module

public import UniqueCFT.Lattice.Report.Arc.EntryJacobian

/-! Reading the product of a candidate bilinear pairing and the
Jacobian in the quotient. Symmetry may be verified after projection
to every complex arc, keeping the same pairing for all such tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open Report.Null Report.Arc Module
open scoped TensorProduct

variable {E σ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype σ] [DecidableEq σ] (b : Basis σ ℝ E) (F : E → E) {N : ℕ} (hz : F 0 = 0)

abbrev EntryPairing (N : ℕ) :=
  (EntryRing b F N ⊗[ℝ] E) →ₗ[EntryRing b F N] (EntryRing b F N ⊗[ℝ] E) →ₗ[EntryRing b F N]
    EntryRing b F N

def pairingMatrix (P : EntryPairing b F N) (i j : σ) :=
  P (1 ⊗ₜ[ℝ] b i) (1 ⊗ₜ[ℝ] b j)

theorem entryProduct_pairing (ha : AnalyticAt ℝ F 0) (P : EntryPairing b F N) (i j : σ) :
    entryProduct b F (pairingMatrix b F P) i j =
      P (1 ⊗ₜ[ℝ] b i) (taylorMap (entryBase b F N hz) (entryPoint b F N) F (1 ⊗ₜ[ℝ] b j)) := by
  rw [entryProduct,entry_jacobian b F N hz ha,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [TensorProduct.tmul_eq_smul_one_tmul (QuotientRing.read (realResidual b F) N (realColumn b F k j)),map_smul,smul_eq_mul,mul_comm]
  rfl

def CompatiblePairing (P : EntryPairing b F N) : Prop :=
  ∀ n ≤ N, ∀ ψ : EntryRing b F N →ₐ[ℝ] RealJet n, ∀ i j : σ,
    ψ (P (1 ⊗ₜ[ℝ] b i) (taylorMap (entryBase b F N hz) (entryPoint b F N) F (1 ⊗ₜ[ℝ] b j))) =
    ψ (P (1 ⊗ₜ[ℝ] b j) (taylorMap (entryBase b F N hz) (entryPoint b F N) F (1 ⊗ₜ[ℝ] b i)))

theorem QuotientTest.of_pairings {B : E →L[ℝ] E →L[ℝ] ℝ} (ha : AnalyticAt ℝ F 0)
    (h : ∀ N : ℕ, ∃ P : EntryPairing b F N,
      (∀ i j, (entryBase b F N hz).residue (pairingMatrix b F P i j) = B (b j) (b i)) ∧
      CompatiblePairing b F hz P) : QuotientTest b F B hz := by
  intro N
  obtain ⟨P,hp,hs⟩ := h N
  refine ⟨pairingMatrix b F P,hp,?_⟩
  intro n hn ψ i j
  rw [entryProduct_pairing b F hz ha,entryProduct_pairing b F hz ha]
  exact hs n hn ψ i j

end UniqueCFT.Rigidity.Arc
end
