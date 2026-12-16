module

public import UniqueCFT.Geometry.Pulse.Separate
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.FunProp

/-!
The defining strict inequalities are open for continuous frame data.
Compactness of the rim and the outer boundary gives a common neighborhood
for all spacelike separation tests at once.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Set Filter
open scoped Topology

open Wedge

variable {R L : ℝ} {right : Bool} {p : Point} {b c : ℝ → ℝ}

theorem isOpen_spacelike_family {A : Type*} [TopologicalSpace A] {K : Set A}
    {f : A → Point} (hK : IsCompact K) (hf : Continuous f) :
    IsOpen {p : Point | ∀ u ∈ K, spacelike p (f u)} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  change ∀ᶠ y in 𝓝 p, ∀ u ∈ K, spacelike y (f u)
  apply hK.eventually_forall_of_forall_eventually
  intro u hu
  have h : IsOpen {z : Point × A | spacelike z.1 (f z.2)} := by
    unfold spacelike
    exact isOpen_lt continuous_const (by fun_prop)
  exact h.eventually_mem (hp u hu)

theorem isOpen_rim_test (R : ℝ) (right : Bool) :
    IsOpen {p : Point | ∀ u ∈ Icc (-R) R, spacelike p (rim R right u)} :=
  isOpen_spacelike_family isCompact_Icc (by unfold rim; fun_prop)

theorem isOpen_outside (R : ℝ) (right : Bool) : IsOpen {p | outside R right p} := by
  simp only [outside, ofPred_and]
  refine IsOpen.inter ?_ (IsOpen.inter ?_ (isOpen_rim_test R right)) <;>
    exact isOpen_lt (by fun_prop) (by fun_prop)

theorem isOpen_rawArm (R L : ℝ) (right : Bool) (hb : Continuous b) (hc : Continuous c) :
    IsOpen (rawArm R L right b c) := by
  have hu := isOpen_spacelike_family (isCompact_boundary R)
    (f := fun z => cap R right (z.2 * L) (b (z.2 * L)) (c (z.2 * L)) z.1)
    (by unfold cap; fun_prop)
  simp only [rawArm, ofPred_and]
  refine (isOpen_outside R right).inter (IsOpen.inter ?_ hu)
  exact isOpen_lt (by fun_prop) (by fun_prop)

theorem arm_eq_rawArm (R L : ℝ) (right : Bool) (hb : Continuous b) (hc : Continuous c) :
    arm R L right b c = rawArm R L right b c :=
  (isOpen_rawArm R L right hb hc).interior_eq

theorem mem_disk_iff :
    p ∈ disk R ↔ |p.2.2| < R ∧ |p.2.1| < width R p.2.2 ∧
      ∀ right, ∀ u ∈ Icc (-R) R, spacelike p (rim R right u) := by
  have h : IsOpen {p : Point | ∀ right, ∀ u ∈ Icc (-R) R, spacelike p (rim R right u)} := by
    simp only [Bool.forall_bool, ofPred_and]
    exact (isOpen_rim_test R false).inter (isOpen_rim_test R true)
  have h' : IsOpen {p : Point | |p.2.2| < R ∧ |p.2.1| < width R p.2.2 ∧
      ∀ right, ∀ u ∈ Icc (-R) R, spacelike p (rim R right u)} := by
    simp only [ofPred_and]
    refine IsOpen.inter ?_ (IsOpen.inter ?_ h) <;> exact isOpen_lt (by fun_prop) (by fun_prop)
  rw [disk, h'.interior_eq]
  rfl


end UniqueCFT.Geometry.Pulse
end
