module

public import UniqueCFT.Model.Report.Projection.Packet
import Mathlib.Tactic.Ring

/-! A single derivative step produces exponentially small layers.
At level k a square-root cutoff is sufficient to identify all the
retained layers with physical magnetic packets. The omitted part is
estimated in the original Banach norm before taking the quotient. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Coupling Lift Null
open QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial (Ambient inside packetRadius localSpace LocalFunctional)
open scoped Classical Topology

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

private theorem power_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (l : ℕ) (x : E) : ‖(A^l) x‖ ≤ ‖A‖^l * ‖x‖ := by
  induction l with
  | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_mul]
  | succ l ih =>
    rw [pow_succ',mul_apply_eq_comp,pow_succ',mul_assoc]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

private theorem observed_tail {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] E) (q : E →L[ℝ] F) (x y : E)
    (l : ℕ) {C t : ℝ} (ht : 0 ≤ t) (h : ‖A x-y‖ ≤ C*t) :
    ‖q ((A^(l+1)) x) - q ((A^l) y)‖ ≤ max C (‖q‖*C) * ‖A‖^l * t := by
  rw [pow_succ,mul_apply_eq_comp,← map_sub,← map_sub]
  exact (q.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
    ((power_norm A l _).trans (mul_le_mul_of_nonneg_left h (by positivity)))
      (norm_nonneg _)).trans (le_trans (by ring_nf; exact le_rfl)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_right C (‖q‖*C)) (by positivity : 0 ≤ ‖A‖^l)) ht)))

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {μ : FieldLaw} {n : ℕ} {w : Radial.Weight} {a : P.menu.A} {D : Radial.Step P n w a}
    {u : Radial.Space P.menu.A} {Δ : ℝ} {K : Kernel P.menu.A} {mesh : ℕ → ℝ}
    (h : Chain D u μ Δ K)
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    {ρ : ℝ} {Φ : LocalFunctional μ (Target h.fixed w a) ρ}
    (hΦ : Φ.value = value h.fixed w a)
    (hu : u ∈ D.inputs) (ho : Odd n) (hn : 1 < n)
    (hobs : ∀ v l, observe h.fixed w a ((D.evenDerivative u ^ l) v) =
      observe h.fixed w a ((D.evenFixedPart u ^ l) v))

include hΦ hu ho hn hobs

theorem packet_sum {R : ℝ} (hL : Local K R)
    (V : ℕ → (Site → P.menu.A) → ℝ) (hr : ∀ m, Reads (box m) (V m))
    (he : ∀ m x, V m (P.menu.flip ∘ x) = V m x)
    {b : ℕ → ℝ} (hb : ∀ m x, |V m x| ≤ b m) :
    ∀ᶠ k : ℕ in atTop,
      observe h.fixed w a ((D.evenDerivative u ^ k)
        (∑ m ∈ Finset.range (Nat.sqrt (n^k)), bracket w a (V m))) =
          Φ.block hμ hcf.1 (n^k) (fun m => readField μ hL a (box m) (V m)) := by
  rw [← map_add_atTop_eq_nat 1,eventually_map]
  filter_upwards [packet_cutoff hn] with k hk
  rw [hobs,map_sum,map_sum,LocalFunctional.block]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hΦ]
  exact packet_layer h hμ hL hu ho (hr m) (he m)
    ((abs_nonneg _).trans (hb m (fun _ => a))) (hb m) k (hk m (Finset.mem_range.mp hm))

theorem weighted_layers (x : Radial.Space P.menu.A)
    (V : ℕ → (Site → P.menu.A) → ℝ) {C γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ < 1)
    (hr : ∀ m, Reads (box m) (V m)) (he : ∀ m y, V m (P.menu.flip ∘ y) = V m y)
    (hb : ∀ m y, |V m y| ≤ C*γ^m)
    (ht : ∀ l, ‖D.evenDerivative u x - ∑ m ∈ Finset.range l, bracket w a (V m)‖ ≤ C*γ^l) :
    ∃ v : ℕ → Ambient μ, ∃ B M γ : ℝ, 0 ≤ M ∧ 0 ≤ γ ∧ γ < 1 ∧
      (∀ m, v m ∈ localSpace μ (inside (packetRadius m))) ∧
      (∀ m, ‖v m‖ ≤ B*γ^m) ∧ ∀ᶠ k : ℕ in atTop,
        ‖observe h.fixed w a ((D.evenDerivative u ^ (k+1)) x) -
          Φ.block hμ hcf.1 (n^k) v‖ ≤ B * M^k * γ^(Nat.sqrt (n^k)) := by
  obtain ⟨R,_,hR,hL⟩ := h.fixed.support
  let q := observe h.fixed w a
  refine ⟨fun m => readField μ hL a (box m) (V m),max C (‖q‖*C),‖D.evenDerivative u‖,γ,
    norm_nonneg _,hγ,hγ',fun m => readField_local μ hL (hR.trans (P.radius_lt _)) a m (V m),
    fun m => ?_,?_⟩
  · exact (readField_bound μ hL a m ((abs_nonneg _).trans (hb m (fun _ => a))) (hb m)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hγ _))
  filter_upwards [packet_sum h hμ hcf hΦ hu ho hn hobs hL V hr he
    (b := fun m => C*γ^m) hb] with k hk
  rw [← hk]
  exact observed_tail _ q _ _ k (pow_nonneg hγ _) (ht _)

end UniqueCFT.Report.Projection
end
