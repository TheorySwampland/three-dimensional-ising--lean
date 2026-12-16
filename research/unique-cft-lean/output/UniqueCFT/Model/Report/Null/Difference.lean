module

public import UniqueCFT.Model.Report.Null.FiniteReading
public import UniqueCFT.Conformal.Radial.Difference
import Mathlib.Tactic.Positivity

/-! Finite lattice differences have vanishing readings below their
order, uniformly in the size of the finite support. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory Filter Lift
open _root_.UniqueCFT.Radial (Ambient reading_spec)
open Coupling (shiftLp shift_preserving)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box mem_box_iff_latticeRadius_le)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {A : Type} [Fintype A] {K : Kernel A} {R Δ : ℝ}
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (hL : Local K R) (hr : R < 1/2) (a : A) {S : Finset Site} {f : ↥(localized A)}

theorem iterated_shift (i : Site) (hf : Reads S f.val) (k : ℕ) :
    (∃ T, Reads T (((shiftMap A i-1)^k) f).val) ∧
      (read hμ hcf hL hr a (((shiftMap A i-1)^k) f)).val =
      ((((shiftLp hμ (latticePoint 1 i)).toLinearMap-1 : Module.End ℝ (Ambient μ)) ^ k)
        (read hμ hcf hL hr a f).val) := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero]
    exact ⟨⟨S,hf⟩,rfl⟩
  | succ k ih =>
    obtain ⟨⟨T,hT⟩,he⟩ := ih
    let g := ((shiftMap A i-1)^k) f
    have hg : Reads T g.val := hT
    rw [pow_succ',pow_succ']
    constructor
    · refine ⟨Projection.move i T ∪ T,?_⟩
      intro x y hxy
      exact congrArg₂ (· - ·) (reads_shiftMap i hg x y
        (fun _ hj => hxy _ (Finset.mem_union_left _ hj)))
        (hg x y (fun _ hj => hxy _ (Finset.mem_union_right _ hj)))
    change (read hμ hcf hL hr a (shiftMap A i g - g)).val = _
    rw [map_sub,Submodule.coe_sub,read_shiftMap hμ hcf hL hr a i hg]
    unfold g
    rw [he]
    rfl

theorem difference_zero (i : Site) (N : ℕ) :
    ∃ k : ℕ, ∀ f : ↥(localized A), ∀ j, Reads (box j) f.val →
      ∀ d ∈ Set.Icc (0:ℝ) N,
        radialRead hμ hcf hL hr a d (((shiftMap A i-1)^k) f) = 0 := by
  refine ⟨N+1,fun f j hf d hd => ?_⟩
  apply Subtype.ext
  have hh := reading_spec hcf.1 d (read hμ hcf hL hr a (((shiftMap A i-1)^(N+1)) f))
  rw [(iterated_shift hμ hcf hL hr a i hf (N+1)).2,read_finite hμ hcf hL hr a hf] at hh
  have hk : d < ((N+1 : ℕ):ℝ) := hd.2.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self N))
  exact hh.unique (_root_.UniqueCFT.Radial.difference_zero hμ hcf (latticePoint 1 i)
    hk (by positivity) (readField_box μ hL hr a j f.val))

end UniqueCFT.Report.Null
end
