module

public import UniqueCFT.Model.Report.Null.LowPacket
public import UniqueCFT.Lattice.Report.Null.Resampling.Invariant

/-! Difference orders can be chosen simultaneously over a bounded
interval of levels. Only finitely many actual eigenvalues occur
there, and the remaining target spaces are zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Radial (level finite_level finite_levels)
open _root_.UniqueCFT.Report.Radial (Weight Space)
open Resampling
open scoped Classical TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {Δ : ℝ} {K : Kernel P.menu.A}
    {n : ℕ} {hn : 0 < n} {i : P.menu.I} {w : Weight} {a : P.menu.A}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P i μ n hn Δ K)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {B : Base A}
    {q : A ⊗[ℝ] Space P.menu.A} (hq : realPart B q = encoded P μ K w a)
    (hc : RegularEnergy w a q)
    (L : ∀ e : ℝ, A ⊗[ℝ] ↥(localized P.menu.A) →ₗ[A] A ⊗[ℝ] ↥(level hcf.1 e))
    (hl : let _ := localTopology P.menu.A; ∀ e, ScalarRead (A := A)
      (E := ↥(localized P.menu.A)) (H := ↥(level hcf.1 e)) (L e))
    (hz : ∀ e x, x ∈ extended B w a q → L e x = 0)

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

include hμ

omit [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A] [MeasurableSpace P.menu.A]
  [MeasurableSingletonClass P.menu.A] in
theorem finite_levels_test (D : ℕ) :
    ∃ s : Finset ℝ, ∀ V, (∀ e ∈ s, L e V = 0) →
      ∀ e ∈ Set.Icc (0:ℝ) D, L e V = 0 := by
  let hf := finite_levels hμ hcf D
  refine ⟨hf.toFinset,fun V hv e he => ?_⟩
  by_cases ht : e ∈ hf.toFinset
  · exact hv e ht
  refine coefficient_ext (A := A) (S := ↥(level hcf.1 e)) (L e V) ?_
  intro l
  let y : level hcf.1 e := coefficient (S := ↥(level hcf.1 e)) l (L e V)
  show y = 0
  by_contra hy
  exact ht (hf.mem_toFinset.mpr ⟨he.1,he.2,y.val,fun hh => hy (Subtype.ext hh),
    Module.End.mem_eigenspace_iff.mp y.property⟩)

include h hq hc hl hz in
theorem finite_differences (D : ℕ) (z : Site) :
    ∃ N : ℕ, ∀ V, ∀ e ∈ Set.Icc (0:ℝ) D,
      L e (((shiftA A P.menu.A z - 1)^N) V) = 0 := by
  have hu : realDifference (kernelAt w a (realPart B q)) z := by
    rw [hq]
    have he : kernelAt w a (encoded P μ K w a) =
        rapidNull (kernel w (encoded P μ K w a)) a := by
      ext f
      exact kernelAt_iff w (h.realized.encoded_spec w a).mem f
    rw [he]
    exact fixed_difference hμ hcf h w a z
  have hd (e : ℝ) : ∃ k : ℕ, ∀ V, L e (((shiftA A P.menu.A z-1)^k) V) = 0 := by
    have := finite_level hμ hcf.1 e
    exact extended_difference (H := ↥(level hcf.1 e)) B w a q hc.compatible z hu
      (extended_shift B w a q hc z) (L := L e) (hl e) (hz e)
  choose k hk using hd
  obtain ⟨s,hs⟩ := finite_levels_test hμ hcf L D
  refine ⟨s.sup k,fun V => hs _ (fun e he => ?_)⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := k) he)
  rw [hm,pow_add,mul_apply_eq_comp]
  exact hk e _

end UniqueCFT.Report.Null
end
