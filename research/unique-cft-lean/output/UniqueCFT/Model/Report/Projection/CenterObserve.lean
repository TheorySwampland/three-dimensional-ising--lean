module

public import UniqueCFT.Model.Report.Projection.Spectrum
public import UniqueCFT.Conformal.Radial.FixedBlock
import Mathlib.Tactic.Ring

/-! For a fixed point of the linearized report transfer, the
instrument observation is constant along powers. The actual magnetic
block formula identifies it with the degree-three coordinate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open MeasureTheory Filter QFTModel.Ising3D Lift Null
open QFTModel.Ising3D.QuantumFieldTheory
open _root_.UniqueCFT.Radial (Ambient inside packetRadius localSpace LocalFunctional
  coordinate summable_packet_weight)
open scoped Classical Topology

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

private theorem fixed_tail {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] E) (q : E →L[ℝ] F) (x y : E)
    (l : ℕ) {C t : ℝ} (hx : A x = x) (h : ‖x-y‖ ≤ C*t) :
    ‖q x - q ((A^l) y)‖ ≤ ‖q‖ * C * ‖A‖^l * t := by
  have he (k : ℕ) : ‖x - (A^k) y‖ ≤ ‖A‖^k * (C*t) := by
    induction k with
    | zero => simpa only [pow_zero,one_apply_eq_self,one_mul] using h
    | succ k ih =>
      rw [pow_succ',mul_apply_eq_comp,pow_succ',mul_assoc]
      exact (show ‖x - A ((A^k) y)‖ ≤ ‖A‖ * ‖x - (A^k) y‖ from
        by simpa only [map_sub,hx] using A.le_opNorm (x - (A^k) y)).trans
          (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
  rw [← map_sub]
  exact (q.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (he l)
    (norm_nonneg _)).trans_eq (by ring))

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {μ : FieldLaw} {n : ℕ} {w : Radial.Weight} {a : P.menu.A} {D : Radial.Step P n w a}
    {u : Radial.Space P.menu.A} {Δ R : ℝ} {K : Kernel P.menu.A} {mesh : ℕ → ℝ}
    (h : Chain D u μ Δ K)
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (hL : Local K R) (hr : R < 1/2)
    (hu : u ∈ D.inputs) (ho : Odd n) (hn : 1 < n)
    (hobs : ∀ v l, observe h.fixed w a ((D.evenDerivative u ^ l) v) =
      observe h.fixed w a ((D.evenFixedPart u ^ l) v))

include hμ hr hu ho hn hobs

theorem center_observe {v : Radial.Space P.menu.A} (hv : D.evenDerivative u v = v)
    (V : ℕ → (Site → P.menu.A) → ℝ) {C γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ < 1)
    (hf : ∀ m, Reads (box m) (V m)) (he : ∀ m y, V m (P.menu.flip ∘ y) = V m y)
    (hb : ∀ m y, |V m y| ≤ C*γ^m)
    (ht : ∀ l, ‖v - ∑ m ∈ Finset.range l, bracket w a (V m)‖ ≤ C*γ^l)
    (hz : Tendsto (fun l : ℕ => ∑ j ∈ Finset.range l,
      coordinate hcf.1 3 (packetRadius j) (readField μ hL a (box j) (V j))) atTop (𝓝 0)) :
    observe h.fixed w a v = 0 := by
  obtain ⟨ρ,hρ,Φ,hΦ,hp⟩ := functional h.fixed w a hμ hcf h.transfer.ratio
  let f := fun m => readField μ hL a (box m) (V m)
  refine Φ.fixed_block hμ hcf hρ hp hn (v := f)
    (fun m => readField_local μ hL hr a m (V m))
    (summable_packet_weight hγ hγ' (C := C) (fun m =>
      readField_bound μ hL a m ((abs_nonneg _).trans (hb m (fun _ => a))) (hb m))) hz ?_
  let q := observe h.fixed w a
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (Scaling.tendsto_block_tail hn (norm_nonneg (D.evenDerivative u)) hγ hγ' (‖q‖*C))
  filter_upwards [packet_sum h hμ hcf hΦ hu ho hn hobs hL V hf he
    (b := fun m => C*γ^m) hb] with k hk
  unfold f
  rw [← hk]
  exact fixed_tail (D.evenDerivative u) q v _ k hv (ht _)

end UniqueCFT.Report.Projection
end
