module

public import UniqueCFT.Analysis.Modular.Bisognano.Control
public import UniqueCFT.Analysis.Modular.Bisognano.Packet
import Mathlib.Tactic.Positivity

/-!
# Uniform rapid decay of all transformed test derivatives

The integration by parts identity can be used arbitrarily often.
Only the single undifferentiated bound on the enlarged region is needed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Bisognano

open Complex MeasureTheory Filter
open scoped ContDiff Topology

variable {m : ℕ} {K S T : Set (Flat m)} {D : Set ℂ} {P : Phase m} {F : ℂ → Flat m → ℂ}

namespace Packet

theorem uniform (h : Packet P K S F) (hc : Control P D K S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ D, ∀ p, ‖F z p‖ ≤ C := by
  induction h with
  | zero => exact ⟨0,le_rfl,fun _ _ _ => (norm_zero : ‖(0:ℂ)‖ = 0).le⟩
  | @atom a g ha hg =>
    obtain ⟨B,hB,hb⟩ := hc.transform_bound hg
    obtain ⟨A,ha'⟩ := ha.bound 0
    refine ⟨|A| * B, by positivity, fun z hz p => ?_⟩
    by_cases hp : p ∈ S
    · have hu : ‖a p‖ ≤ A := by simpa using ha' p
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (hu.trans (le_abs_self _)) (hb z hz p hp) (norm_nonneg _) (abs_nonneg _)
    · dsimp only
      rw [image_eq_zero_of_notMem_tsupport (mt (@ha.support p) hp), ofReal_zero, zero_mul,
        norm_zero]
      positivity
  | add _ _ hf hg =>
    obtain ⟨A,hA,ha⟩ := hf
    obtain ⟨B,hB,hb⟩ := hg
    exact ⟨A+B, add_nonneg hA hB,
      fun z hz p => (norm_add_le _ _).trans (add_le_add (ha z hz p) (hb z hz p))⟩
  | mul hB _ hf =>
    obtain ⟨A,hA,ha⟩ := hf
    obtain ⟨B,hb⟩ := hc.compact.exists_bound_of_continuousOn hB.continuous.continuousOn
    refine ⟨|B| * A, by positivity, fun z hz p => ?_⟩
    rw [norm_mul]
    exact mul_le_mul ((hb z hz).trans (le_abs_self _)) (ha z hz p) (norm_nonneg _) (abs_nonneg _)

theorem rapid (h : Packet P K S F) (hc : Control P D K S) (k : ℕ) :
    ∃ C : ℝ, ∀ z ∈ D, ∀ p, ‖p‖ ^ k * ‖F z p‖ ≤ C := by
  induction k generalizing F with
  | zero =>
    obtain ⟨C,_,hC⟩ := h.uniform hc
    exact ⟨C, fun z hz p => by simpa using hC z hz p⟩
  | succ k ih =>
    choose C hC using fun i : Fin m => ih (h.coordinate i)
    refine ⟨∑ i, |C i|, fun z hz p => ?_⟩
    have hu : ‖(‖p‖^k * ‖F z p‖ : ℝ) • p‖ ≤ ∑ i, |C i| := by
      apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ∑ i, |C i|)).mpr
      intro i
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hv := hC i z hz p
      rw [norm_mul, Complex.norm_real, mul_comm ‖p i‖, ← mul_assoc] at hv
      exact hv.trans ((le_abs_self _).trans (Finset.single_le_sum
        (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_right_comm] at hu
    rw [pow_succ]
    exact hu

theorem jet_bound (h : Packet P K S F) (hc : Control P D K S) (k n : ℕ) :
    ∃ C : ℝ, ∀ z ∈ D, ∀ p, ‖p‖ ^ k * ‖iteratedFDeriv ℝ n (F z) p‖ ≤ C :=
  iterated_decay (P := Packet P K S) (fun _ hf => hf.slice) (fun _ hf => hf.derivative)
    (fun _ hf => hf.rapid hc) h k n

theorem jet_entire (h : Packet P K S F) (n : ℕ) (p : Flat m) :
    Differentiable ℂ (fun z => iteratedFDeriv ℝ n (F z) p) :=
  iterated_hol (P := Packet P K S) (fun _ hf => hf.slice) (fun _ hf => hf.derivative)
    (fun _ hf => hf.entire) h n p

end Packet

end UniqueCFT.Modular.Bisognano
end
