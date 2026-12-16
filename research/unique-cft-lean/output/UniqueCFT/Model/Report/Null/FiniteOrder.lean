module

public import UniqueCFT.Model.Report.Null.LowPacket
public import UniqueCFT.Lattice.Report.Null.Order.Stationary
public import UniqueCFT.Lattice.Report.Null.Order.Submodule

/-! The actual low-energy cutoff over a finite augmented algebra.
Each coordinate can pay any prescribed polynomial cost in any
fixed localized seminorm after finitely many markers are removed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Truncation
open _root_.UniqueCFT.Radial (level finite_level)
open _root_.UniqueCFT.Report.Radial (Weight Space)
open scoped Classical TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {R Δ : ℝ} {K : Kernel P.menu.A}
    {n : ℕ} {hn : 0 < n} {i : P.menu.I} {w : Weight} {a : P.menu.A}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P i μ n hn Δ K) (hL : Local K R) (hr : R < 1/2)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {B : Base A}
    {q : A ⊗[ℝ] Space P.menu.A} (hq : Resampling.realPart B q = encoded P μ K w a)
    (hc : Resampling.Compatible w a q)
    (L : ∀ e : ℝ, A ⊗[ℝ] ↥(localized P.menu.A) →ₗ[A] A ⊗[ℝ] ↥(level hcf.1 e))
    (hb : ∀ e, B.Small 1 (L e - (radialRead hμ hcf hL hr a e).baseChange A))
    (hl : let _ := localTopology P.menu.A; ∀ e, ScalarRead (A := A)
      (E := ↥(localized P.menu.A)) (H := ↥(level hcf.1 e)) (L e))
    (hz : ∀ e x, x ∈ Resampling.extended B w a q → L e x = 0)

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 120000

include h hq hb hl in
omit [FiniteDimensional ℝ A] in
private theorem improved_real :
    Improves B (fun D : ℕ => {x | ∀ e ∈ Set.Icc (0:ℝ) D, L e x = 0})
      (Resampling.base w a (Resampling.realPart B q)) := by
  rw [hq]
  exact submodule_improves (B := B) (level hcf.1) (finite_level hμ hcf.1)
    (radialRead hμ hcf hL hr a) (radialSection hμ hcf hL h.realized) L hb hl
    (section_diagonal hμ hcf h hL hr a) (section_orthogonal hμ hcf h hL hr a)
    w a (encoded P μ K w a) (packet_control hμ hcf h hL hr a w)

include h hq hc hb hl hz

theorem finite_order (d s : ℕ) :
    ∃ D : ℕ, ∀ V, (∀ e ∈ Set.Icc (0:ℝ) D, L e V = 0) →
      ∀ l : A →ₗ[ℝ] ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, (1+(k:ℝ))^d *
        gauge s (coefficient l (Resampling.project B w a q k V)) ≤ C := by
  refine Truncation.truncate w a q hc ?_ ?_ (improved_real hμ hcf h hL hr hq L hb hl) d s
  · intro i j hij V hV e he
    exact hV e ⟨he.1,he.2.trans (Nat.cast_le.mpr hij)⟩
  intro D V hV j e he
  rw [project_stationary hc (L e) (hz e)]
  exact hV e he

end UniqueCFT.Report.Null
end
