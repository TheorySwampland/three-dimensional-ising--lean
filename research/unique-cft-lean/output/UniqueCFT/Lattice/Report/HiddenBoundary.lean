module

public import UniqueCFT.Lattice.Report.HiddenDistance
import IsingI.Harnack.Cut
import Mathlib.Tactic.Ring

/-! One full layer of hidden pins separates the enclosed reports
from all exterior information. Its spin cylinder is independent of
the private labels and their likelihood constants. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Hidden

open QFTModel.Ising3D MeasureTheory Mixing Seam
open Entropy (Pattern readPattern cylinder)
open Collar (pin)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius latticeRadius_eq_zero)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D : ℕ} {V : Allowed P D} (H : Hidden V)
    {U S : Finset Site} {i : Site} {u : H.Mask}

structure Wall (U S : Finset Site) : Prop where
  apart : Disjoint U S
  covers : ∀ i ∈ U, ∀ j, latticeRadius (j-i) ≤ 1 → j ∈ U ∨ j ∈ S

theorem around_wall (i : Site) (r : ℕ) : Wall (around i r) (around i (r+1) \ around i r) := by
  refine ⟨Finset.disjoint_sdiff, ?_⟩
  intro z hz w hw
  by_cases h : w ∈ around i r
  · exact Or.inl h
  · exact Or.inr (Finset.mem_sdiff.mpr ⟨mem_around.mpr ((IsingI.Harnack.radius_triangle w z i).trans
      (by have := mem_around.mp hz; omega)),h⟩)

theorem Wall.boundary (h : Wall U S) (hD : 0 < D) :
    UniqueCFT.Transfer.Boundary (↑(U.biUnion (cell D))) (S.biUnion (cell D)) := by
  intro n x hx y hy
  right
  by_cases hc : latticeRadius (y.val - x.val) ≤ 1
  · obtain ⟨z,hz,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨w,hw⟩ := exists_cell hD y.val
    rcases h.covers z hz w (adjacent_cells hx hw hc) with h₁|h₂
    · exact False.elim (hy (Finset.mem_biUnion.mpr ⟨w,h₁,hw⟩))
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨w,h₂,hw⟩)
  · exact Or.inr (IsingI.Harnack.cut x.val 1 x y
      (by rw [sub_self,latticeRadius_eq_zero.mpr rfl]; decide) (lt_of_not_ge hc))

def Pinned (S : Finset Site) (u : H.Mask) : Prop := ∀ i ∈ S, ∃ v, u i = some v

theorem wall_pin (hp : H.Pinned S u) :
    ∃ w : Pattern (S.biUnion (cell D)), ∀ b : Site → P.menu.A,
      ∃ c : ℝ, H.evidence S b u = fun σ => c * pin w σ := by
  let v (i : Site) : Pattern (cell D i) :=
    match u i with
    | none => fun _ => false
    | some t => t.1
  obtain ⟨w,hw⟩ := factors_pin (D := D) (J := S)
    (K := fun i => pin (v i)) (fun i _ => ⟨v i,rfl⟩)
  refine ⟨w,fun b => ?_⟩
  let c (i : Site) := match u i with
    | none => (0:ℝ)
    | some t => H.atom i (b i) t
  refine ⟨∏ i ∈ S, c i, ?_⟩
  funext σ
  rw [← hw, factors, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  obtain ⟨t,ht⟩ := hp i hi
  simp only [v,c,ht,weight]

end UniqueCFT.Report.Hidden
end
