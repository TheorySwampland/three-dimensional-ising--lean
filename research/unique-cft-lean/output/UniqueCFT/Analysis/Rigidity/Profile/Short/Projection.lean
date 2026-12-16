module

public import UniqueCFT.Analysis.Rigidity.Profile.Short.Table
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reading a fixed linear projection of a profile. In particular,
we may evaluate the slots only after the full matrix normalization.
The requested vectors need not be eigenvectors of the transfer. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile.Short

open Set Filter
open scoped ContDiff

variable {ι κ V W : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {b d : ℕ} {S : Set (Config ι)} {i : ι} {r : ℝ} {δ : Gap κ}
    {v : Config (Option ι) → Point κ} {u : Nodes ι → Grid κ}

theorem Bounds.map {F : Config (Option ι) → V} (h : Bounds b S i F)
    (P : V →L[ℝ] W) : Bounds b S i (fun y => P (F y)) := by
  obtain ⟨Q,hQ⟩ := h
  refine ⟨Q,fun p => ?_⟩
  obtain ⟨t,D,ht,hD,he⟩ := hQ p
  refine ⟨t,‖P‖*D,ht,by positivity,?_⟩
  intro n x hx y hy hr hd
  obtain ⟨hu,hv⟩ := he n x hx y hy hr hd
  refine ⟨P.contDiff.contDiffAt.comp y hu,fun j => ?_⟩
  have hl := along_axis hu j
  have ht : iteratedDeriv p (fun t : ℝ => P (F (y+t • Pi.single j 1))) 0 =
      P (iteratedDeriv p (fun t : ℝ => F (y+t • Pi.single j 1)) 0) := by
    change iteratedDeriv p (P ∘ fun t : ℝ => F (y+t • Pi.single j 1)) 0 = _
    rw [iteratedDeriv_eq_iteratedFDeriv,
      P.iteratedFDeriv_comp_left hl (by simp : (p : WithTop ℕ∞) ≤ ∞)]
    rfl
  rw [ht,mul_assoc,mul_div_assoc]
  exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _))

structure Projection (b : ℕ) (δ : Gap κ) (W : Type*) [NormedAddCommGroup W]
    [NormedSpace ℝ W] where
  Input : Type*
  [group : NormedAddCommGroup Input]
  [space : NormedSpace ℝ Input]
  [complete : CompleteSpace Input]
  source : Source b δ Input
  read : Input →L[ℝ] W

attribute [instance] Projection.group Projection.space Projection.complete

namespace Projection

variable (P : Projection b δ W)

def value (x : Point κ) := P.read (P.source.value x)
def entry (n : ℕ) (z : Grid κ) := P.read (P.source.entry n z)

include P in
theorem base : 2 ≤ b := P.source.law.base

theorem bounds {c : ℝ} (hv : View v) (hs : Stable δ c) (hc : Covered S i δ v) :
    Bounds b S i (fun y => P.value (v y)) :=
  (hv.bounds hs hc P.source.law).map P.read

omit [DecidableEq ι] in
theorem compare [Nonempty κ] (h : Located b d S i r δ u) :
    Power (zone b d S i r) (scale b)
      (fun j => P.entry (level d j.1) (u j.2.2)) ∧
    Rapid (zone b d S i r) (scale b)
      (fun j => P.value (site b (level d j.1) (u j.2.2)) -
        P.entry (level d j.1) (u j.2.2)) := by
  obtain ⟨⟨p,D,hD,hd⟩,he⟩ := h.compare P.source
  constructor
  · refine ⟨p,‖P.read‖*D,by positivity,?_⟩
    filter_upwards [hd] with j hj
    rw [entry,mul_assoc]
    exact (P.read.le_opNorm _).trans (mul_le_mul_of_nonneg_left hj (norm_nonneg _))
  intro q
  obtain ⟨K,hK,hk⟩ := he q
  refine ⟨‖P.read‖*K,by positivity,?_⟩
  filter_upwards [hk] with j hj
  rw [value,entry,←map_sub,mul_div_assoc]
  exact (P.read.le_opNorm _).trans (mul_le_mul_of_nonneg_left hj (norm_nonneg _))

end Projection
end UniqueCFT.Rigidity.Profile.Short
end
