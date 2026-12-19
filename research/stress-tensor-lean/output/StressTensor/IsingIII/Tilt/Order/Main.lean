module

public import StressTensor.IsingIII.Tilt.Basic
public import StressTensor.IsingIII.OPE.Buffered.Tube.Order.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Choose a direction separating points at each common time. Sorting
by time and then by projection fixes a single permutation valid for
all sufficiently small positive angles. -/

@[expose] public section
namespace StressTensor.IsingIII.Tilt

open Filter QFTInfra.Foundation
open StressTensor.IsingIII.OPE.Buffered.Tube (Compatible)
open scoped Topology

variable {n : ℕ} {X : Config 2 n}

#check @proj
#check @clock
#check @Compatible
#check @Set.Finite.exists_notMem
#check @Circle.coe_exp
#check @Complex.exp_ofReal_mul_I_re
#check @Complex.exp_ofReal_mul_I_im
#check @Complex.norm_mul_cos_arg
#check @Complex.norm_mul_sin_arg
#check @Tuple.monotone_sort
#check @Monotone.strictMono_of_injective
#check @Prod.Lex.lt_iff'
#check @Real.sin_pos_of_pos_of_lt_pi
#check @Filter.eventually_all

/-- A finite set of slopes accounts for every possible coincidence
between projected points with distinct last coordinates. -/
private theorem separating_projection (hX : Function.Injective X) :
    ∃ v : Circle, Function.Injective (fun i => (X i 0, proj v (X i))) := by
  let bad := fun p : Fin n × Fin n =>
    (X p.2 1 - X p.1 1) / (X p.1 2 - X p.2 2)
  obtain ⟨s, hs⟩ := (Set.finite_range bad).exists_notMem
  let z : ℂ := ⟨1, s⟩
  let v := Circle.exp z.arg
  have hre : ‖z‖ * (v : ℂ).re = 1 := by
    change ‖z‖ * (Circle.exp z.arg : ℂ).re = z.re
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.norm_mul_cos_arg]
  have him : ‖z‖ * (v : ℂ).im = s := by
    change ‖z‖ * (Circle.exp z.arg : ℂ).im = z.im
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.norm_mul_sin_arg]
  have hp (x : Point 2) : ‖z‖ * proj v x = x 1 + s * x 2 := by
    rw [proj, mul_add, ← mul_assoc, hre, one_mul, ← mul_assoc, him]
  refine ⟨v, ?_⟩
  intro i j he
  have ht : X i 0 = X j 0 := congrArg Prod.fst he
  have hv : proj v (X i) = proj v (X j) := congrArg Prod.snd he
  have h : X i 1 + s * X i 2 = X j 1 + s * X j 2 := by
    rw [← hp, ← hp, hv]
  have h₂ : X i 2 = X j 2 := by
    by_contra hn
    apply hs
    refine ⟨(i, j), ?_⟩
    change (X j 1 - X i 1) / (X i 2 - X j 2) = s
    apply (div_eq_iff (sub_ne_zero.mpr hn)).mpr
    linarith only [h]
  rw [h₂] at h
  have h₁ := add_right_cancel h
  apply hX
  funext k
  fin_cases k
  · exact ht
  · exact h₁
  · exact h₂

/-- The projection orders every pair of equal-time slots, including
nonconsecutive slots in the same block. -/
theorem ordered_projection (hX : Function.Injective X) :
    ∃ (v : Circle) (π : Equiv.Perm (Fin n)), Compatible X π ∧
      ∀ i j, i < j → X (π i) 0 = X (π j) 0 → proj v (X (π i)) < proj v (X (π j)) := by
  obtain ⟨v, hv⟩ := separating_projection hX
  let key := fun i => toLex (X i 0, proj v (X i))
  let π := Tuple.sort key
  have hi : Function.Injective key := fun _ _ he => hv (toLex.injective he)
  have hm : StrictMono (key ∘ π) :=
    (Tuple.monotone_sort key).strictMono_of_injective (hi.comp π.injective)
  have ho {i j : Fin n} (hij : i < j) :
      X (π i) 0 ≤ X (π j) 0 ∧
        (X (π i) 0 = X (π j) 0 → proj v (X (π i)) < proj v (X (π j))) :=
    Prod.Lex.lt_iff'.mp (hm hij)
  refine ⟨v, π, ?_, fun _ _ hij => (ho hij).2⟩
  intro i j hij
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  exact (ho h).1

private theorem clock_limit (v : Circle) (x : Point 2) :
    Tendsto (fun t => clock v t x) (𝓝[>] 0) (𝓝 (x 0)) := by
  have hc : Continuous (fun t => clock v t x) := by unfold clock; fun_prop
  rw [← show clock v 0 x = x 0 by simp [clock]]
  exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private theorem clock_lt {v : Circle} {x y : Point 2} (ht : x 0 ≤ y 0)
    (hp : x 0 = y 0 → proj v x < proj v y) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, clock v t x < clock v t y := by
  rcases ht.eq_or_lt with h | h
  · have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < Real.pi :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds Real.pi_pos)
    filter_upwards [hpos, hsmall] with t ht hu
    rw [clock, clock, h]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (hp h)
      (Real.sin_pos_of_pos_of_lt_pi ht hu)) _
  exact (clock_limit v x).eventually_lt (clock_limit v y) h

theorem ordered_tilt_of_ties {v : Circle} {π : Equiv.Perm (Fin n)}
    (hp : ∀ i, 0 < X i 0) (hπ : Compatible X π)
    (hs : ∀ i j, i < j → X (π i) 0 = X (π j) 0 → proj v (X (π i)) < proj v (X (π j))) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (∀ i, 0 < clock v t (X (π i))) ∧
      StrictMono (fun i => clock v t (X (π i))) := by
  have ho : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i j, i < j →
      clock v t (X (π i)) < clock v t (X (π j)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun hij => ?_
    exact clock_lt (hπ hij.le) (hs i j hij)
  exact (eventually_all.mpr fun i => (clock_limit v (X (π i))).eventually_const_lt (hp (π i))).and
    (ho.mono fun _ ht _ _ hij => ht _ _ hij)

theorem ordered_tilt_ties (hX : Function.Injective X) (hp : ∀ i, 0 < X i 0) :
    ∃ (v : Circle) (π : Equiv.Perm (Fin n)), Compatible X π ∧
      (∀ i j, i < j → X (π i) 0 = X (π j) 0 → proj v (X (π i)) < proj v (X (π j))) ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, (∀ i, 0 < clock v t (X (π i))) ∧
        StrictMono (fun i => clock v t (X (π i))) := by
  obtain ⟨v, π, hπ, hs⟩ := ordered_projection hX
  exact ⟨v, π, hπ, hs, ordered_tilt_of_ties hp hπ hs⟩

theorem ordered_tilt (hX : Function.Injective X) (hp : ∀ i, 0 < X i 0) :
    ∃ (v : Circle) (π : Equiv.Perm (Fin n)), Compatible X π ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, (∀ i, 0 < clock v t (X (π i))) ∧
        StrictMono (fun i => clock v t (X (π i))) := by
  obtain ⟨v, π, hπ, _, ho⟩ := ordered_tilt_ties hX hp
  exact ⟨v, π, hπ, ho⟩

#check @ordered_projection
#print axioms ordered_projection
#check @ordered_tilt_of_ties
#print axioms ordered_tilt_of_ties
#check @ordered_tilt_ties
#print axioms ordered_tilt_ties
#check @ordered_tilt
#print axioms ordered_tilt

end StressTensor.IsingIII.Tilt
