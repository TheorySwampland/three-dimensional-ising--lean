module

public import UniqueCFT.Model.Report.Null.VacuumUnit
public import UniqueCFT.Model.Report.Null.PhysicalShift
public import UniqueCFT.Lattice.Report.Null.VacuumRead
import Mathlib.Tactic.Linarith

/-! A nonconstant translation polynomial at residual multiplier one
would have a strictly negative real energy. The full vacuum functional
is therefore translation invariant on the integer lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Radial (level central finite_level)
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical Topology TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hL : Local K R) (hr : R < 1/2) (hn : 1 < n)
    {A : Type} [CommRing A] [Algebra ℝ A] {B : Base A}
    {Q : System B ((realMode hμ hcf h hs hk hf hL hr hn 0).scalar A)}
    {ι : P.menu.A → P.menu.A}
    (hi : ∀ᵐ X ∂μ.toMeasure, ∀ b, (K (central.sample X)).mass (ι b) = (K X).mass b)

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

include hi in
theorem vacuum_no_leading (Q : System B ((realMode hμ hcf h hs hk hf hL hr hn 0).scalar A))
    (k : ℕ) (hpos : 0 < k) :
    NoLeading B (LinearMap.range Q.σ) Q.R (LinearMap.baseChange A (tableSpin P.menu.flip))
      (LinearMap.baseChange A (tableInvert ι)) ((n:A)^k * 1) k A := by
  refine Q.noLeading (realMode hμ hcf h hs hk hf hL hr hn (-(k:ℝ)))
    (realMode_transfer hμ hcf h hs hk hf hL hr hn _ _)
    (realMode_embedding hμ hcf h hs hk hf hL hr hn _ _) ?_
    (realMode_spin hμ hcf h hs hk hf hL hr hn _)
    (realMode_invert hμ hcf h hs hk hf hL hr hn hi _) ?_
  · rw [realMode_value,neg_mul_neg,mul_comm (Real.log (n:ℝ)),Real.exp_natCast_mul,
      Real.exp_log (by positivity : 0 < (n:ℝ)),map_pow,map_natCast,mul_one]
  intro y
  exact negative_level hμ hcf (neg_neg_of_pos (Nat.cast_pos.mpr hpos)) _

variable [FiniteDimensional ℝ A]
    (m : Marker Q)
    (hl : let _ := localTopology P.menu.A; ScalarRead (A := A) (E := ↥(localized P.menu.A))
      (H := ↥(level hcf.1 0)) m.L)
    {q : A ⊗[ℝ] Space P.menu.A}
    (he : LinearMap.range Q.σ = Resampling.extended B w a q)
    (hp : ∀ l : A →ₗ[ℝ] ℝ, coefficient l q ∈ (Submodule.span ℝ (P.states w a)).topologicalClosure)
    (hR : ∀ (i : Site) x, shiftA A P.menu.A i (Q.R x) - Q.R (shiftA A P.menu.A (n • i) x) ∈
      LinearMap.range Q.σ)

include hi hl he hp hR in
theorem vacuum_shift (J : A ⊗[ℝ] ↥(level hcf.1 0) →ₗ[A] A)
    (hc : ∀ y, J (m.C y) = J y)
    (hS : ∀ x, J (m.L ((tableSpin P.menu.flip).baseChange A x)) = J (m.L x))
    (hI : ∀ x, J (m.L ((tableInvert ι).baseChange A x)) = J (m.L x))
    (i : Site) : ∀ x, J (m.L (shiftA A P.menu.A i x)) = J (m.L x) := by
  have := finite_level hμ hcf.1 0
  obtain ⟨ht,hk'⟩ := m.toReadout.span_difference hμ hcf h rfl hl he hp i
  have hc' : B.Small 1 ((LinearMap.id : A →ₗ[A] A) - (1:A) • LinearMap.id) := by
    intro x
    rw [one_smul,sub_self,LinearMap.zero_apply]
    exact Submodule.zero_mem _
  refine leading_invariant (L := J.comp m.L) (b := n) hc' ?_ ?_ ht
    (fun x => by rw [shiftA_pow]; exact hR i x)
    (shiftA_spin A i P.menu.flip) (shiftA_invert A i ι) hS hI
    (vacuum_no_leading hμ hcf h hs hk hf hL hr hn hi Q) ?_
  · intro x
    rw [LinearMap.comp_apply,m.LR,hc]
    rfl
  · intro x hx
    rw [LinearMap.comp_apply,m.toReadout.kill_range hx,map_zero]
  obtain ⟨k,hk'⟩ := hk'
  exact ⟨k,fun x => by rw [LinearMap.comp_apply,hk',map_zero]⟩

end UniqueCFT.Report.Null
end
