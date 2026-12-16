module

public import UniqueCFT.Model.Report.Null.RealMode
public import UniqueCFT.Lattice.Report.Arc.Far.Expand
public import UniqueCFT.Lattice.Report.Arc.Exchange
public import UniqueCFT.Lattice.Report.Null.Scalar

/-! A finite sum over the actual radial spectrum removes all
readouts up to a prescribed cutoff. At a missing exponent the
entire target tensor space is zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical Topology TensorProduct


variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {B : Base A} {q : A ⊗[ℝ] Space P.menu.A}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]

open _root_.UniqueCFT.Radial (level finite_levels)
open Arc (Mark)
open Arc.Far

variable (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)

def retainedLevels (L : ℝ) (N : ℕ) :=
  (finite_levels hμ hcf N).toFinset.filter (L ≤ ·)

theorem level_range {N : ℕ} {L d : ℝ} (hd : d ∈ retainedLevels hμ hcf L N) :
    d ∈ Set.Icc L (N:ℝ) := by
  obtain ⟨he,hl⟩ := Finset.mem_filter.mp hd
  exact ⟨hl,((finite_levels hμ hcf N).mem_toFinset.mp he).2.1⟩

omit [FiniteDimensional ℝ A] in
theorem absent_level {N : ℕ} {d : ℝ} (hd : d ∈ Set.Icc (0:ℝ) N)
    (he : d ∉ (finite_levels hμ hcf N).toFinset)
    (x : Mark A ↥(level hcf.1 d)) : x = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul c v =>
    have hv : v = 0 := by
      apply Subtype.ext
      change v.val = 0
      by_contra hn
      exact he ((finite_levels hμ hcf N).mem_toFinset.mpr
        ⟨hd.1,hd.2,v.val,hn,Module.End.mem_eigenspace_iff.mp v.property⟩)
    rw [hv,TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx,hy,add_zero]

omit [FiniteDimensional ℝ A] in
theorem remove_levels
    {E : Type} [AddCommGroup E] [Module A E]
    (L : ∀ d, E →ₗ[A] Mark A ↥(level hcf.1 d))
    (M : ∀ d, Mark A ↥(level hcf.1 d) →ₗ[A] E)
    (hlm : ∀ d v, L d (M d v) = v)
    (ho : ∀ d e, d ≠ e → (L d).comp (M e) = 0) (V : E) {r : ℝ}
    (hz : ∀ e < r, L e V = 0) (N : ℕ) :
    ∀ e ∈ Set.Icc (0:ℝ) N,
      L e (V - ∑ d ∈ retainedLevels hμ hcf r N, M d (L d V)) = 0 := by
  intro e he
  by_cases hh : e ∈ (finite_levels hμ hcf N).toFinset
  · exact expand_filter hlm ho V (fun d _ => hz d) e hh
  exact absent_level hμ hcf he hh _

end UniqueCFT.Report.Null
end

