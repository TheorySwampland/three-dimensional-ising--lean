module

public import IsingI.Barrier.Optimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separation by the positive-magnetization set

At the optimizing coupling, a positive bond can only join magnetizations
of the same strict sign. The positive part therefore misses the separator
and splits along the original cut. Swapping two spin configurations on
one side gives pressure additivity without enumerating components.
-/

@[expose] public section
noncomputable section
namespace IsingI.Barrier

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open Set
open scoped Classical

variable {V : Type*} [Fintype V] {K J : V → V → ℝ} {u v b : V → ℝ}
  {F S : Set V}

private def mix (S : Set V) (σ τ : V → Bool) (i : V) : Bool :=
  if i ∈ S then σ i else τ i

private def exchange (S : Set V) :
    ((V → Bool) × (V → Bool)) ≃ ((V → Bool) × (V → Bool)) where
  toFun p := (mix S p.1 p.2, mix S p.2 p.1)
  invFun p := (mix S p.1 p.2, mix S p.2 p.1)
  left_inv := by
    rintro ⟨σ, τ⟩
    ext i <;> by_cases hi : i ∈ S <;> simp [mix, hi]
  right_inv := by
    rintro ⟨σ, τ⟩
    ext i <;> by_cases hi : i ∈ S <;> simp [mix, hi]

/-- For uncoupled sides, putting both fields in the first copy and zero
in the second has the same weight as putting each field in its own copy. -/
private theorem exchange_mass (hu : ∀ i, i ∉ S → u i = 0) (hv : ∀ i, i ∈ S → v i = 0)
    (hcut : ∀ i j, i ∈ S → j ∉ S → K i j = 0 ∧ K j i = 0) (σ τ : V → Bool) :
    mass K u (mix S σ τ) * mass K v (mix S τ σ) =
      mass K (u + v) σ * mass K 0 τ := by
  simp only [mass, ← Real.exp_add]
  congr 1
  unfold hamiltonian
  rw [add_add_add_comm, add_add_add_comm
    (∑ i, ∑ j, K i j * sgn (σ i) * sgn (σ j))]
  congr 1
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp [mix, hi, hj]
    · simp [(hcut i j hi hj).1]
    · simp [(hcut j i hj hi).2]
    · simp [mix, hi, hj, add_comm]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simp [mix, hi, hv i hi]
  simp [mix, hi, hu i hi]

theorem P_add_cut (hu : ∀ i, i ∉ S → u i = 0) (hv : ∀ i, i ∈ S → v i = 0)
    (hcut : ∀ i j, i ∈ S → j ∉ S → K i j = 0 ∧ K j i = 0) :
    P K (u + v) = P K u + P K v := by
  have h := Equiv.sum_comp (exchange S)
    (fun p => mass K u p.1 * mass K v p.2)
  have he : part K (u + v) * part K 0 = part K u * part K v := by
    simp only [Fintype.sum_prod_type, exchange, Equiv.coe_fn_mk,
      exchange_mass hu hv hcut] at h
    simpa only [part, Finset.sum_mul_sum] using h
  have hl := congrArg Real.log he
  rw [Real.log_mul (part_pos K _).ne' (part_pos K _).ne',
    Real.log_mul (part_pos K _).ne' (part_pos K _).ne'] at hl
  unfold P
  linarith

/-- Nonnegative fields increase the pressure in every nonnegative direction. -/
theorem P_mono_field (hK : ∀ i j, 0 ≤ K i j) (hu : 0 ≤ u) (huv : u ≤ v) :
    P K u ≤ P K v := by
  refine le_trans (le_add_of_nonneg_right ?_) (tangent K u v)
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (sub_nonneg.mpr (huv i)) (mean_nonneg K hK u hu i)

/-- Truncation to sites of positive magnetization can only increase the
compensated pressure. This treats all nonpositive components at once. -/
theorem Optimum.truncate_le (ho : Optimum K (u + v) F b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (m : V → ℝ) (hm : m = mean K (u + v - b)) :
    P K (u + v - b) ≤ P K ((fun i => if 0 < m i then u i else 0) +
      (fun i => if 0 < m i then v i else 0)) := by
  refine le_trans (le_add_of_nonneg_right ?_) (tangent K _ _)
  apply Finset.sum_nonneg
  intro i _
  subst m
  have hzero := ho.product i
  by_cases h : 0 < mean K (u + v - b) i
  · simp only [Pi.add_apply, Pi.sub_apply, h, ↓reduceIte, sub_sub_cancel, hzero, le_refl]
  simp only [Pi.add_apply, Pi.sub_apply, ite_eq_right h, zero_add, zero_sub, neg_mul,
    sub_mul, hzero, sub_zero]
  exact neg_nonneg.mpr
    (mul_nonpos_of_nonneg_of_nonpos (add_nonneg (hu i) (hv i)) (le_of_not_gt h))

omit [Fintype V] in
private theorem trunc_nonneg {m : V → ℝ} (hu : 0 ≤ u) :
    0 ≤ (fun i => if 0 < m i then u i else 0) := by
  intro i
  dsimp only
  split
  · exact hu i
  exact le_rfl

omit [Fintype V] in
private theorem trunc_le {m : V → ℝ} (hu : 0 ≤ u) :
    (fun i => if 0 < m i then u i else 0) ≤ u := by
  intro i
  dsimp only
  split
  · exact le_rfl
  exact hu i

/-- The retained positive sites form a union of components. Separation of
the original sources splits this union into two uncoupled sides. -/
theorem Optimum.split (ho : Optimum K (u + v) F b) (hK : K ∈ Icc 0 J)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : Separates J F u v)
    (hbond : ∀ i j, 0 < K i j →
      0 < mean K (u + v - b) i * mean K (u + v - b) j) :
    P K (u + v - b) ≤ P K u + P K v := by
  obtain ⟨S, hSu, hSv, hc⟩ := hs
  let m := mean K (u + v - b)
  let T := {i | i ∈ S ∧ 0 < m i}
  let f := fun i => if 0 < m i then u i else 0
  let g := fun i => if 0 < m i then v i else 0
  have hf (i : V) (hi : i ∉ T) : f i = 0 := by
    by_cases hm : 0 < m i
    · exact (ite_eq_left hm).trans (hSu i (fun h => hi ⟨h, hm⟩))
    exact ite_eq_right hm
  have hg (i : V) (hi : i ∈ T) : g i = 0 := by simp [g, hSv i hi.1]
  have hsep (i j : V) (hi : i ∈ T) (hj : j ∉ T) : K i j = 0 ∧ K j i = 0 := by
    have hnon (hm : 0 < m j) : J i j = 0 ∧ J j i = 0 :=
      hc i j hi.1 (fun h => hj ⟨h, hm⟩)
        (fun h => hi.2.not_ge (ho.nonpos i h)) (fun h => hm.not_ge (ho.nonpos j h))
    constructor
    · by_contra hne
      have hp := (show 0 ≤ K i j from hK.1 i j).lt_of_ne (Ne.symm hne)
      have hm : 0 < m j := pos_of_mul_pos_right (hbond i j hp) hi.2.le
      exact (hp.trans_le (hK.2 i j)).ne' (hnon hm).1
    · by_contra hne
      have hp := (show 0 ≤ K j i from hK.1 j i).lt_of_ne (Ne.symm hne)
      have hm : 0 < m j := pos_of_mul_pos_left (hbond j i hp) hi.2.le
      exact (hp.trans_le (hK.2 j i)).ne' (hnon hm).2
  calc
    _ ≤ P K (f + g) := ho.truncate_le hu hv m rfl
    _ = P K f + P K g := P_add_cut hf hg hsep
    _ ≤ _ := add_le_add
      (P_mono_field hK.1 (trunc_nonneg hu) (trunc_le hu))
      (P_mono_field hK.1 (trunc_nonneg hv) (trunc_le hv))

end IsingI.Barrier
