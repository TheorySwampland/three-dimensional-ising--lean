module

public import UniqueCFT.Conformal.Radial.PacketBlock
public import UniqueCFT.Conformal.Radial.Expansion
public import UniqueCFT.Analysis.Scaling.Assemble

/-! Compact block updates with a local insertion formula have an
invariant splitting. Only the observed powers enter the formula,
so it applies after passing to the quotient by changes of kernel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.LocalFunctional

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Filter Report.Response.Block
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ ρ : ℝ} {b : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : LocalFunctional μ F ρ)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)

def block (hs : IsScaleCovariant μ Δ) (N : ℕ) (v : ℕ → Ambient μ) :=
  ∑ m ∈ Finset.range (Nat.sqrt N), ∑ i : Index N,
    h.value (place hμ hs (latticePoint (N:ℝ)⁻¹ i.val) ((N:ℝ)⁻¹) (v m))

variable [CompleteSpace F]

theorem expansion_of_block (hρ : 0 < ρ) (hp : h.Periodic hμ) (hb : 1 < b)
    {X : Type*} (G : X → ℕ → F)
    (hG : ∀ x, ∃ v : ℕ → Ambient μ,
      (∀ m, v m ∈ localSpace μ (inside (packetRadius m))) ∧
        Summable (fun m => (packetRadius m)^8 * ‖v m‖) ∧
          Tendsto (fun n : ℕ => G x n - h.block hμ hcf.1 (b^n) v) atTop (𝓝 0)) :
    ∃ Λ : Finset ℝ, (∀ z ∈ Λ, 1 ≤ z) ∧ ∀ x, ∃ c : ℝ → F,
      Tendsto (fun n : ℕ => G x n - ∑ z ∈ Λ, (z^n) • c z) atTop (𝓝 0) := by
  refine h.expansion_of_table hμ hcf hρ hp hb G fun x => ?_
  obtain ⟨v,hv,hs,hx⟩ := hG x
  obtain ⟨w,hw,he⟩ := h.table_of_block hμ hcf.1 hρ hp hv hs
  refine ⟨w,hw,hx.congr' ?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hb).eventually he] with n hn
  exact congrArg (G x n - ·) hn.symm

theorem split_of_block (hρ : 0 < ρ) (hp : h.Periodic hμ) (hb : 1 < b)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {A : E →L[ℝ] E} {q : E →L[ℝ] F}
    (hA : IsCompactOperator A)
    (hq : ∀ x : E, q x = 0 → Tendsto (fun n : ℕ => (A^n) x) atTop (𝓝 0))
    (hG : ∀ x, ∃ v : ℕ → Ambient μ,
      (∀ m, v m ∈ localSpace μ (inside (packetRadius m))) ∧
        Summable (fun m => (packetRadius m)^8 * ‖v m‖) ∧
          Tendsto (fun n : ℕ => q ((A^n) x) - h.block hμ hcf.1 (b^n) v) atTop (𝓝 0)) :
    Nonempty (Scaling.Split A) := by
  obtain ⟨_,hl,he⟩ := h.expansion_of_block hμ hcf hρ hp hb (fun x n => q ((A^n) x)) hG
  exact Scaling.split_of_expansion hA hq hl he

end UniqueCFT.Radial.LocalFunctional
end
