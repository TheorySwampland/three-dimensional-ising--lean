module

public import StressTensor.IsingIII.Collision.Mirror
import Mathlib.Tactic.FinCases

/-! A common neighborhood on which both approaches to a collision have
four distinct positions at every sufficiently small positive parameter. -/

@[expose] public section
namespace StressTensor.IsingIII.Collision.Domain

open Filter QFTInfra.Foundation
open scoped Topology

theorem isOpen_region : IsOpen region := by
  have h (i : Fin 4) : Continuous (fun x : Space => x i) := continuous_apply _
  exact (isOpen_ne_fun (h 1) continuous_const).inter
    ((isOpen_ne_fun (h 0) (h 2)).inter
      ((isOpen_ne_fun (h 0) (h 3)).inter (isOpen_ne_fun (h 2) (h 3))))

/-- The reflection preserves nonzero half-displacements. -/
theorem reflect_ne_zero {u : Point 2} (hu : u ≠ 0) : reflect u ≠ 0 := by
  intro h
  apply hu
  funext i
  have hi := congrFun h i
  fin_cases i <;> simpa [reflect] using hi

/-- Positive scaling keeps the two inner positions distinct in either orientation. -/
theorem inner_ne (b : Bool) {t : ℝ} {x : Space} (ht : 0 < t) (hx : x 1 ≠ 0) :
    place b t x 0 ≠ place b t x 1 := by
  let u := if b then reflect (x 1) else x 1
  have hu : u ≠ 0 := by
    cases b
    · exact hx
    · exact reflect_ne_zero hx
  intro e
  change x 0 + t • u = x 0 - t • u at e
  rw [sub_eq_add_neg] at e
  apply smul_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0) (smul_ne_zero ht.ne' hu)
  rw [two_smul]
  exact add_eq_zero_iff_eq_neg.mpr (add_left_cancel e)

theorem continuous_place (b : Bool) : Continuous (fun p : ℝ × Space => place b p.1 p.2) := by
  have hx (i : Fin 4) : Continuous (fun p : ℝ × Space => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  have hu : Continuous (fun p : ℝ × Space => if b then reflect (p.2 1) else p.2 1) := by
    cases b
    · exact hx 1
    · have h (i : Fin 3) : Continuous (fun p : ℝ × Space => p.2 1 i) :=
        (continuous_apply i).comp (hx 1)
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact h 0
      · exact h 1
      · exact (h 2).neg
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (hx 0).add (continuous_fst.smul hu)
  · exact (hx 0).sub (continuous_fst.smul hu)
  · exact hx 2
  · exact hx 3

private theorem injective_four {v : Space} (h01 : v 0 ≠ v 1) (h02 : v 0 ≠ v 2)
    (h03 : v 0 ≠ v 3) (h12 : v 1 ≠ v 2) (h13 : v 1 ≠ v 3) (h23 : v 2 ≠ v 3) :
    Function.Injective v := by
  intro i j he
  fin_cases i <;> fin_cases j <;> simp_all

/-- In a common open neighborhood of any allowed collision, both pairs
of moving inner points stay away from both exterior points. -/
theorem neighborhood_of_mem {c : Space} (hc : c ∈ region) :
    ∃ U : Set Space, IsOpen U ∧ c ∈ U ∧ U ⊆ region ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ U, ∀ b : Bool, Function.Injective (place b t x) := by
  have sep : ∀ᶠ p : ℝ × Space in 𝓝 (0, c), ∀ b : Bool,
      place b p.1 p.2 0 ≠ p.2 2 ∧ place b p.1 p.2 0 ≠ p.2 3 ∧
      place b p.1 p.2 1 ≠ p.2 2 ∧ place b p.1 p.2 1 ≠ p.2 3 := by
    refine eventually_all.mpr fun b => ?_
    have h (i : Fin 4) : Continuous (fun p : ℝ × Space => place b p.1 p.2 i) :=
      (continuous_apply i).comp (continuous_place b)
    have k (i : Fin 4) : Continuous (fun p : ℝ × Space => p.2 i) :=
      (continuous_apply i).comp continuous_snd
    apply ((isOpen_ne_fun (h 0) (k 2)).inter ((isOpen_ne_fun (h 0) (k 3)).inter
      ((isOpen_ne_fun (h 1) (k 2)).inter (isOpen_ne_fun (h 1) (k 3))))).mem_nhds
    simp [place, hc.2.1, hc.2.2.1]
  obtain ⟨I, V, hI, h0, hV, hcV, h⟩ := mem_nhds_prod_iff'.mp sep
  refine ⟨V ∩ region, hV.inter isOpen_region, ⟨hcV, hc⟩, Set.inter_subset_right, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hI.mem_nhds h0), self_mem_nhdsWithin]
    with t ht ht' x hx b
  obtain ⟨h02, h03, h12, h13⟩ := h (a := (t, x)) ⟨ht, hx.1⟩ b
  exact injective_four (inner_ne b ht' hx.2.1) h02 h03 h12 h13 hx.2.2.2.2

theorem neighborhood :
    ∃ U : Set Space, IsOpen U ∧ base ∈ U ∧ U ⊆ region ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ U, ∀ b : Bool, Function.Injective (place b t x) :=
  neighborhood_of_mem base_mem

end StressTensor.IsingIII.Collision.Domain
