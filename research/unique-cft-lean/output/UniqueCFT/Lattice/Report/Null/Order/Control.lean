module

public import UniqueCFT.Lattice.Report.Null.Resampling.Result
import Mathlib.Tactic.Ring

/-! Polynomial bounds on the localized seminorms of a family of
operators. Allow both a polynomial loss in radius and a fixed
increase in the input seminorm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Truncation

open QFTModel.Ising3D Radial Resampling
open scoped Classical TensorProduct

variable {Y : Type} {ι : Type*}

def cost (j : ℕ) : ℝ := 1+j

theorem one_le_cost (j : ℕ) : 1 ≤ cost j := le_add_of_nonneg_right (Nat.cast_nonneg j)

theorem cost_pos (j : ℕ) : 0 < cost j := zero_lt_one.trans_le (one_le_cost _)

theorem cost_mono {d t : ℕ} (h : d ≤ t) (j : ℕ) : cost j ^ d ≤ cost j ^ t :=
  pow_le_pow_right₀ (one_le_cost _) h

def Control (U : ℕ → Module.End ℝ ↥(localized Y)) : Prop :=
  ∀ p : ℕ, ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ j f, gauge p (U j f) ≤ C * cost j ^ d * gauge d f

namespace Control

variable {U V : ℕ → Module.End ℝ ↥(localized Y)}

theorem raise {p d t : ℕ} {C : ℝ} {g : ↥(localized Y)} (hC : 0 ≤ C)
    (h : ∀ j f, gauge p (U j f) ≤ C * cost j ^ d * gauge d f)
    (ht : d ≤ t) (j : ℕ) :
    gauge p (U j g) ≤ C * cost j ^ t * gauge t g :=
  (h j g).trans (mul_le_mul (mul_le_mul_of_nonneg_left (cost_mono ht j) hC)
    (gauge_mono _ ht) (apply_nonneg _ _) (mul_nonneg hC (pow_nonneg (cost_pos _).le _)))

theorem add (hU : Control U) (hV : Control V) : Control (fun j => U j + V j) := by
  intro p
  obtain ⟨d,C,hC,h⟩ := hU p
  obtain ⟨t,D,hD,h'⟩ := hV p
  refine ⟨max d t,C+D,add_nonneg hC hD,fun j f => ?_⟩
  rw [LinearMap.add_apply,add_mul,add_mul]
  exact (map_add_le_add _ _ _).trans (add_le_add
    (raise hC h (le_max_left _ _) j) (raise hD h' (le_max_right _ _) j))

theorem sub (hU : Control U) (hV : Control V) : Control (fun j => U j - V j) := by
  have hn : Control (fun j => -V j) := by
    intro p
    obtain ⟨t,D,hD,h⟩ := hV p
    exact ⟨t,D,hD,fun j f => by rw [LinearMap.neg_apply,map_neg_eq_map]; exact h _ _⟩
  rw [show (fun j => U j - V j) = (fun j => U j + -V j) by
    funext j
    apply LinearMap.ext
    intro f
    rw [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.neg_apply,sub_eq_add_neg]]
  exact hU.add hn

theorem sum (s : Finset ι) (U : ι → ℕ → Module.End ℝ ↥(localized Y)) (h : ∀ i, Control (U i)) :
    Control (fun j => ∑ i ∈ s, U i j) := by
  induction s using Finset.induction with
  | empty =>
    refine fun p => ⟨0,0,le_rfl,fun _ _ => ?_⟩
    simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem comp (hU : Control U) (hV : Control V) : Control (fun j => (U j).comp (V j)) := by
  intro p
  obtain ⟨d,C,hC,h⟩ := hU p
  obtain ⟨t,D,hD,h'⟩ := hV d
  refine ⟨d+t,C*D,mul_nonneg hC hD,fun j f => ?_⟩
  have hp := cost_pos j
  refine (h _ _).trans ((mul_le_mul_of_nonneg_left (h' j f) (by positivity)).trans ?_)
  rw [pow_add]
  exact le_trans (le_of_eq (show C * cost j ^ d * (D * cost j ^ t * gauge t f) =
    C * D * (cost j ^ d * cost j ^ t) * gauge t f by ring))
    (mul_le_mul_of_nonneg_left (gauge_mono _ (Nat.le_add_left t d)) (by positivity))

theorem of_continuous {U : Module.End ℝ ↥(localized Y)}
    (h : let _ := localTopology Y; Continuous U) : Control (fun _ => U) := by
  intro p
  obtain ⟨q,C,hC,hb⟩ := gauge_of_continuous h p
  refine ⟨q,C,hC,fun j f => (hb f).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hC (one_le_pow₀ (one_le_cost j))) (apply_nonneg _ _)

theorem real [Fintype Y] (w : Weight) (a : Y) (u : Space Y) : Control (base w a u) :=
  (real_regular w a u).polynomial

end Control

end UniqueCFT.Report.Null.Truncation
end
