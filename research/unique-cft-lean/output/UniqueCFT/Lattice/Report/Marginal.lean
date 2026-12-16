module

public import UniqueCFT.Lattice.Report.Processing
import Mathlib.Tactic.Ring

/-! A weaker hypothesis suffices for the shell comparison. The discrepancy
can be measured after forgetting the conditioning observation. This is
exactly the signed replacement estimate with a second separating surface. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory QFTModel.Ising3D
open Entropy (Pattern cylinder)
open scoped Classical

variable {X Y U V : Type*} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]

/-- A local randomization applied to both true and reconstructed tables
preserves the error bound. -/
theorem variation_randomize (T : X → Law U) (M N : X → Y → ℝ) :
    variation (fun u y => ∑ x, (T x).mass u * M x y)
      (fun u y => ∑ x, (T x).mass u * N x y) ≤ variation M N := by
  simp only [variation, ← Finset.sum_sub_distrib, ← mul_sub]
  refine le_trans (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    Finset.abs_sum_le_sum_abs _ _) ?_
  simp_rw [abs_mul, abs_of_pos (Law.positive _ _)]
  conv_lhs =>
    arg 2
    ext _
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, Law.total, one_mul, le_refl]

namespace Instrument

variable (ν : CriticalState) (P : Instrument U) (Q : Instrument V)
  {s t s' : Finset Site}

/-- Replace the first record by a sample from its posterior given the
report. The report itself is not included in the final comparison. -/
def marginalError (s t : Finset Site) : ℝ :=
  variation (Entropy.Transfer.pair ν.val s t)
    (bridge ((microscopic ν s).posterior (P.given ν s)) (P.jointPattern ν))

theorem marginalError_le (s t : Finset Site) :
    marginalError ν P s t ≤ spinDefect ν P s t := by
  rw [marginalError, ← kernel_weighted]
  exact variation_bridge _ _ _ (sum_between ν P)

/-- After replacing the outer record, apply an independent stochastic
function to the inner record. -/
private theorem outer_onPattern (T : Pattern s' → Law U) (t : Finset Site) :
    variation (jointPattern ν (onPattern T) (s := t))
      (fun u y => bridge ((microscopic ν t).posterior (Q.given ν t))
        (fun v w => (((onPattern T).together Q).law ν.val).mass (w, v)) y u) ≤
      marginalError ν Q t s' := by
  have hp (u : U) (y : Pattern t) :
      (onPattern T).jointPattern ν u y =
        ∑ x, (T x).mass u * Entropy.Transfer.pair ν.val t s' y x := by
    rw [jointPattern, ← sum_cylinder_inter ν s' y (((onPattern T).locality u).integrable ν.val)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [setIntegral_congr_fun
      ((Entropy.measurableSet_cylinder x).inter (Entropy.measurableSet_cylinder y))
      (f := fun σ => ((onPattern T).kernel σ).mass u) (g := fun _ => (T x).mass u)
      (fun _ hx => congrArg (fun z => (T z).mass u) hx.1), setIntegral_const, smul_eq_mul,
      Entropy.Transfer.pair_comm, mul_comm]
    rfl
  have hb (u : U) (y : Pattern t) :
      bridge ((microscopic ν t).posterior (Q.given ν t))
          (fun v w => (((onPattern T).together Q).law ν.val).mass (w, v)) y u =
        ∑ x, (T x).mass u * bridge ((microscopic ν t).posterior (Q.given ν t))
          (Q.jointPattern ν) y x := by
    simp only [bridge, together_onPattern_mass, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  conv_lhs => arg 1; ext u y; rw [hp]
  simp_rw [hb]
  rw [marginalError, variation_swap (Entropy.Transfer.pair _ _ _)]
  exact variation_randomize T _ _

theorem outer_marginal_le (h : P.sites ⊆ s') (t : Finset Site) :
    variation (P.jointPattern ν (s := t))
      (fun u y => bridge ((microscopic ν t).posterior (Q.given ν t))
        (fun v w => ((P.together Q).law ν.val).mass (w, v)) y u) ≤
      marginalError ν Q t s' := by
  obtain ⟨T, hT⟩ := P.exists_onPattern h
  simpa only [variation, jointPattern, together, law, hT] using outer_onPattern ν Q T t

theorem marginal_reconstruction (h : P.sites ⊆ s') (s t : Finset Site) :
    ((microscopic ν s).pair (microscopic ν t)).mean
        (fun z => |Report.kernel ν s t z -
          (separate (P.given ν s) (Q.given ν t) z).mean (observedDensity ν P Q)|) ≤
      marginalError ν P s t + marginalError ν Q t s' := by
  rw [← variation_weighted, ← bridge_weighted, kernel_weighted, bind_given, bind_given,
    observed_weighted]
  apply (variation_triangle _ (bridge ((microscopic ν s).posterior (P.given ν s))
    (P.jointPattern ν)) _).trans
  exact add_le_add le_rfl ((bridge_contraction _ _ _).trans (outer_marginal_le ν P Q h t))

end Instrument
end UniqueCFT.Report
end
