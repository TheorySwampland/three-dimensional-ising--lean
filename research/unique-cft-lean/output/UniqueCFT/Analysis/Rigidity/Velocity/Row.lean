module

public import UniqueCFT.Analysis.Rigidity.Velocity.Scalar
public import UniqueCFT.Analysis.Rigidity.Curve.Select
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-! Fourier elimination of one direction in the unknown velocity.
The new rows are analytic, while membership in the active set is
decided by finitely many analytic signs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set SignType
open scoped Classical

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup V] [Module ℝ V]

structure Row (E V : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup V] [Module ℝ V] where
  val : E → V → ℝ
  analytic : ∀ v, AnalyticAt ℝ (fun x => val x v) 0
  linear : ∀ x t u v, val x (t • u + v) = t*(val x u-val x 0)+val x v

namespace Row

variable {ι : Type*} (P : ι → Row E V) (u : V) (A : ι → Prop)

def slope (p : Row E V) (u : V) (x : E) := p.val x u-p.val x 0

theorem analytic_slope (p : Row E V) (u : V) : AnalyticAt ℝ (p.slope u) 0 :=
  (p.analytic u).sub (p.analytic 0)

def combine (p q : Row E V) (u : V) : Row E V where
  val x v := q.slope u x * p.val x v - p.slope u x * q.val x v
  analytic v := ((q.analytic_slope u).mul (p.analytic v)).sub
    ((p.analytic_slope u).mul (q.analytic v))
  linear x t w v := by rw [p.linear,q.linear]; ring

def reduced : ι ⊕ (ι × ι) → Row E V
  | .inl i => P i
  | .inr (i,j) => (P i).combine (P j) u

def active (x : E) : ι ⊕ (ι × ι) → Prop
  | .inl i => A i ∧ (P i).slope u x = 0
  | .inr (i,j) => A i ∧ A j ∧ (P i).slope u x < 0 ∧ 0 < (P j).slope u x

theorem active_eq {x y : E} (h : ∀ i, sign ((P i).slope u x) = sign ((P i).slope u y)) :
    active P u A x = active P u A y := by
  funext i
  apply propext
  rcases i with i|⟨i,j⟩
  · rw [active,active,← sign_eq_zero_iff,h,sign_eq_zero_iff]
  rw [active,active,← sign_eq_neg_one_iff,← sign_eq_one_iff,h,h,sign_eq_neg_one_iff,sign_eq_one_iff]

def feasible (S : Finset V) (x : E) :=
  ∃ v ∈ Submodule.span ℝ (S : Set V), ∀ i, A i → (P i).val x v ≤ 0

theorem project [Fintype ι] (S : Finset V) (x : E) :
    feasible P A (insert u S) x ↔ feasible (reduced P u) (active P u A x) S x := by
  unfold feasible
  rw [Finset.coe_insert]
  constructor
  · rintro ⟨w,hw,h⟩
    obtain ⟨t,v,hv,rfl⟩ := Submodule.mem_span_insert.mp hw
    have hs := (scalar A (fun i => (P i).slope u x) (fun i => (P i).val x v)).mp
      ⟨t,fun i hi => by simpa only [(P i).linear,slope] using h i hi⟩
    refine ⟨v,hv,?_⟩
    rintro (i|⟨i,j⟩) hi
    · exact hs.1 i hi.1 hi.2
    exact hs.2 i j hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  rintro ⟨v,hv,h⟩
  obtain ⟨t,ht⟩ := (scalar A (fun i => (P i).slope u x) (fun i => (P i).val x v)).mpr
    ⟨fun i hi he => h (.inl i) ⟨hi,he⟩,fun i j hi hj hi' hj' => h (.inr (i,j)) ⟨hi,hj,hi',hj'⟩⟩
  exact ⟨_,Submodule.mem_span_insert.mpr ⟨t,v,hv,rfl⟩,
    fun i hi => by rw [(P i).linear]; exact ht i hi⟩

end Row
end UniqueCFT.Rigidity.Velocity
end
