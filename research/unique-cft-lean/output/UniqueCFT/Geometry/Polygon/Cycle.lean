module

public import UniqueCFT.Geometry.Polygon.Step
public import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A rotation through one negative exterior turn moves the first
generator to the end, with sign reversed. A translation restores the
chosen realization by backward segments. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Polygon

open Set Real Metric
open scoped Topology

variable {m : ℕ} {L : Fin m → ℝ} {z : ℂ} {l h r : ℝ}

/-- Rotation used after each horizontal extension. -/
def cycle (n : ℕ) := Circle.exp (-turn n)

/-- Translation restoring the first endpoint convention. -/
def offset (m : ℕ) (l : ℝ) := (-l) • edgeVector (m+1) (Fin.last m)

theorem edge_exp (n : ℕ) (j : Fin n) :
    edgeVector n j = (Circle.exp ((j:ℝ) * turn n) : ℂ) := by
  apply Complex.ext
  · rw [edgeVector_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  · rw [edgeVector_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

theorem cycle_edge (j : Fin m) :
    (cycle (m+1) : ℂ) * edgeVector (m+1) j.succ = edgeVector (m+1) j.castSucc := by
  rw [cycle, edge_exp, edge_exp, ← Circle.coe_mul, ← Circle.exp_add]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  congr 2
  ring

theorem cycle_last (m : ℕ) :
    (cycle (m+1) : ℂ) = -edgeVector (m+1) (Fin.last m) := by
  have he : (m:ℝ) * turn (m+1) = π + -turn (m+1) := by
    have ht := turn_mul (Nat.succ_pos m)
    change ((m+1:ℕ):ℝ) * turn (m+1) = π at ht
    rw [Nat.cast_add,Nat.cast_one] at ht
    linarith only [ht]
  rw [cycle, edge_exp, Fin.val_last, he, Circle.exp_add, Circle.coe_mul]
  have hp : (Circle.exp π : ℂ) = -1 := by
    apply Complex.ext <;> simp [Circle.coe_exp]
  rw [hp, neg_one_mul, neg_neg]

private theorem dist_cycle (z : ℂ) (a l : ℝ) (t : Fin m → ℝ) :
    dist (offset m l + (cycle (m+1) : ℂ) * z)
      ((∑ i : Fin m, t i • edgeVector (m+1) i.castSucc) +
        (-l-a) • edgeVector (m+1) (Fin.last m)) =
    dist z ((a:ℂ) + ∑ i : Fin m, t i • edgeVector (m+1) i.succ) := by
  have he : (cycle (m+1) : ℂ) * (∑ i : Fin m, t i • edgeVector (m+1) i.succ) =
      ∑ i : Fin m, t i • edgeVector (m+1) i.castSucc := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm,cycle_edge]
  have hu : offset m l + (cycle (m+1) : ℂ) *
      ((a:ℂ) + ∑ i : Fin m, t i • edgeVector (m+1) i.succ) =
      (∑ i : Fin m, t i • edgeVector (m+1) i.castSucc) +
        (-l-a) • edgeVector (m+1) (Fin.last m) := by
    rw [mul_add, he, offset, cycle_last, sub_smul, Complex.real_smul]
    simp only [Complex.real_smul]
    ring
  rw [← hu, dist_add_left, dist_eq_norm, ← mul_sub, norm_mul, Circle.norm_coe, one_mul,
    dist_eq_norm]

theorem mem_cycle (z : ℂ) (L : Fin m → ℝ) (l r : ℝ) :
    z ∈ body (prepend l L) r ↔
      offset m l + (cycle (m+1) : ℂ) * z ∈ body (append L l) r := by
  rw [mem_prepend, mem_append]
  constructor
  · rintro ⟨a,ha,t,ht,hz⟩
    exact ⟨-l-a, ⟨by linarith only [ha.2],by linarith only [ha.1]⟩,t,ht,by
      rwa [dist_cycle]⟩
  · rintro ⟨a,ha,t,ht,hz⟩
    refine ⟨-l-a, ⟨by linarith only [ha.2],by linarith only [ha.1]⟩,t,ht,?_⟩
    rw [← dist_cycle z (-l-a) l, sub_sub_cancel]
    exact hz

theorem partial_cycle (m k : ℕ) (hk : k < m+1) (hl : 0 ≤ l) (hh : 0 ≤ h) (r : ℝ) (z : ℂ) :
    z ∈ extend (partialBody (m+1) k l h r) (-h) 0 ↔
      offset m (l+h) + (cycle (m+1) : ℂ) * z ∈ partialBody (m+1) (k+1) l h r := by
  let L := fun j : Fin m => sideTable (m+1) k l h j.succ
  have he : sideTable (m+1) k l h = prepend l L := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [prepend, sideTable, hk]
    · simp [prepend, L]
  have hf : sideTable (m+1) (k+1) l h = append L (l+h) := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [append, sideTable, show ¬ k + 1 + m < m+1 by omega]
    · simp only [sideTable, Fin.val_castSucc, append, Fin.snoc_castSucc,
        L, Fin.val_succ, show k+1+i.val = k+(i.val+1) by omega]
  rw [partialBody,partialBody,he,hf,extend_prepend hl hh,mem_cycle]

end UniqueCFT.Geometry.Polygon
end
