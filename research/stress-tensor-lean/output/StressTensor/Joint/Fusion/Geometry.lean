module

public import StressTensor.Joint.Fusion.Exchange
import StressTensor.Shear.Cube
import UniqueCFT.Analysis.HarmonicProfile

/-! A separated background and two small independent magnetic shells.
All distance inequalities here use the coordinate sup norm. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {k m : ℕ} {x : Config 2 k} {y : Config 2 m} {p e : Point 2} {ρ r : ℝ}

theorem pair_distance (p : Point 2) (he : radius e = 1) (hr : 0 < r) :
    r ≤ dist (p + r • e) (p - r • e) := by
  rw [dist_eq_norm, show p + r • e - (p - r • e) = (2 * r) • e by
      rw [mul_smul, two_smul]; abel, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h := Shear.radius_bound e
  rw [he] at h
  nlinarith only [mul_le_mul_of_nonneg_left h hr.le]

theorem DisjointRadii.prepend {v : Fin m → ℝ}
    (h : DisjointRadii (Sum.elim x y) (Sum.elim (fun _ => ρ) v)) (hr : 0 < r)
    (hx : ∀ i, r + ρ < dist p (x i)) (hy : ∀ i, r + v i < dist p (y i)) :
    DisjointRadii (Sum.elim x (Fin.cons p y))
      (Sum.elim (fun _ => ρ) (Fin.cons r v)) := by
  constructor
  · rintro (i | j)
    · exact h.1 (.inl i)
    cases j using Fin.cases with
    | zero => exact hr
    | succ j => simpa only [Sum.elim_inr, Fin.cons_succ] using h.1 (.inr j)
  rintro (i | i) (j | j) hij
  · exact h.2 (.inl i) (.inl j) (by simpa using hij)
  · cases j using Fin.cases with
    | zero => simpa only [Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, add_comm, dist_comm]
        using hx i
    | succ j =>
      simpa only [Sum.elim_inl, Sum.elim_inr, Fin.cons_succ] using
        h.2 (.inl i) (.inr j) (by simp)
  · cases i using Fin.cases with
    | zero => exact hx j
    | succ i =>
      simpa only [Sum.elim_inl, Sum.elim_inr, Fin.cons_succ] using
        h.2 (.inr i) (.inl j) (by simp)
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (hij rfl).elim
    | succ j => simpa only [Sum.elim_inr, Fin.cons_zero, Fin.cons_succ] using hy j
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      simpa only [Sum.elim_inr, Fin.cons_zero, Fin.cons_succ, add_comm, dist_comm] using hy i
    | succ j =>
      simpa only [Sum.elim_inr, Fin.cons_succ] using
        h.2 (.inr i) (.inr j) (by simpa using hij)

/-- Room around the marked point and between all background slots. -/
structure Room (x : Config 2 k) (y : Config 2 m) (p : Point 2) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  apart : Apart (Sum.elim (Fin.cons p x) y) ρ

theorem Room.outer (h : Room x y p ρ) (i : Fin k ⊕ Fin m) :
    ρ + ρ < dist p (Sum.elim x y i) := by
  rw [← two_mul]
  cases i with
  | inl i =>
    simpa only [Sum.elim_inl, Fin.cons_zero, Fin.cons_succ] using
      h.apart (.inl 0) (.inl i.succ) (by simpa using (Fin.succ_ne_zero i).symm)
  | inr i => exact h.apart (.inl 0) (.inr i) (by simp)

theorem Room.background (h : Room x y p ρ) :
    DisjointRadii (Sum.elim x y) (Sum.elim (fun _ => ρ) (fun _ => ρ)) := by
  refine ⟨fun i => by cases i <;> exact h.pos, ?_⟩
  let f : Fin k ⊕ Fin m → Fin (k + 1) ⊕ Fin m := Sum.map Fin.succ id
  have hi : Function.Injective f := by
    rintro (i | i) (j | j) <;> simp [f]
  have he (i : Fin k ⊕ Fin m) : Sum.elim (Fin.cons p x) y (f i) = Sum.elim x y i := by
    cases i <;> simp [f]
  intro i j hij
  have ht := h.apart (f i) (f j) (hi.ne hij)
  rw [he, he, two_mul] at ht
  cases i <;> cases j <;> exact ht

theorem Room.pair (h : Room x y p ρ) (he : radius e = 1) (hr : 0 < r) (hs : r < ρ / 2) :
    DisjointRadii (Sum.elim x (Fin.cons (p + r • e) (Fin.cons (p - r • e) y)))
      (Sum.elim (fun _ => ρ) (Fin.cons (r / 16) (Fin.cons (r / 16) (fun _ => ρ)))) := by
  have hn : ‖r • e‖ ≤ r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le ((UniqueCFT.norm_le_euclidean_radius _).trans he.le)
  have ht (u : Point 2) (hu : dist p u ≤ r) (i : Fin k ⊕ Fin m) :
      r / 16 + ρ < dist u (Sum.elim x y i) := by
    linarith only [dist_triangle p u (Sum.elim x y i), h.outer i, hu, hr, hs]
  have hp := ht (p + r • e) (by rw [dist_comm, dist_eq_norm, add_sub_cancel_left]; exact hn)
  have hm := ht (p - r • e) (by rw [dist_eq_norm, sub_sub_cancel]; exact hn)
  refine (h.background.prepend (show 0 < r / 16 by positivity)
    (fun i => hm (.inl i)) (fun i => hm (.inr i))).prepend (by positivity)
    (fun i => hp (.inl i)) ?_
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero]
    linarith only [hr, pair_distance p he hr]
  | succ j => simpa only [Sum.elim_inr, Fin.cons_succ] using hp (.inr j)

end StressTensor.Joint
end
