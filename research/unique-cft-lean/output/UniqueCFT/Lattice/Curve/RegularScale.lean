module

public import UniqueCFT.Lattice.Curve.RollingCone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose all chart lengths before the small displacement parameter.
For a marked vertex the same construction can start at arbitrarily
small radii in the original unperturbed domain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Set Metric Narrow Geometry.Kelvin Planar PlanePartition Filter
open scoped Topology

variable {U W V : Set ℂ} {q : ℂ}

theorem RegularPoint.data (hr : RegularPoint U V q) (h : PlanePartition U W V)
    (hn : U.Nonempty) (hb : Bornology.IsBounded U ∨ Bornology.IsBounded V)
    (hc : Conical U V) (hq : q ∈ closure U ∩ closure V) :
    ∃ l κ e, InwardCone U q l κ e ∧ InwardCone V q l κ (-e) ∧ Disjoint (ball q l) W ∧
      ∃ ρ > 0, ∃ b K, Nonempty (CrossingScale (l/8) ((min κ 1)/4) b K ρ) ∧
        ∀ c : Cutoff, ∀ᶠ t : ℝ in 𝓝[>] 0,
          CrossingData (grow U V (c.width t)) W (rest U V (c.width t)) q e
            (l/8) ((min κ 1)/4) b K ρ := by
  obtain ⟨l,κ,e,a,b,hu,hv,ha,hb',hi,hr⟩ := hr
  have h₁ := hu.radius
  have h₂ := hu.width
  have h₃ := hb'.1
  obtain ⟨δ,hδ,hs⟩ := crossing_scale (l := l/8) (κ := (min κ 1)/4) (b := b/2)
    (K := 16*(1+1/a)) (by positivity) (by positivity) (half_pos h₃)
    (by linarith only [hb'.2]) (by positivity)
  exact ⟨l,κ,e,hu,hv,regular_clear h hi,δ/2,half_pos hδ,_,_,
    hs _ ⟨half_pos hδ,half_lt_self hδ⟩,
    regular_crossing h hn hb hc hq hu hv ha hb' hi hr (half_pos hδ)⟩

theorem SpecialPoint.data (hr : SpecialPoint U W V q) (h : PlanePartition U W V)
    (hq : q ∈ closure U ∩ closure V) :
    ∃ l κ e, InwardCone U q l κ e ∧ InwardCone V q l κ (-e) ∧
      ∀ ε : ℝ, 0 < ε → ∃ l' ∈ Ioc 0 (min ε l), ∃ ρ > 0, ∃ b K,
        Nonempty (CrossingScale (l'/8) ((min κ 1)/4) b K ρ) ∧
        CrossingData U W V q e (l'/8) ((min κ 1)/4) b K ρ := by
  obtain ⟨l,κ,e,K,b,hu,hv,hK,hb,hi⟩ := hr
  refine ⟨l,κ,e,hu,hv,?_⟩
  intro ε hε
  have h₁ := lt_min hε hu.radius
  have h₂ := hu.width
  obtain ⟨δ,hδ,hs⟩ := crossing_scale (l := min ε l / 8) (κ := (min κ 1)/4)
    (by exact div_pos h₁ (by norm_num)) (by positivity) hb.1 hb.2 hK
  exact ⟨_,right_mem_Ioc.mpr h₁,δ/2,half_pos hδ,_,_,hs _ ⟨half_pos hδ,half_lt_self hδ⟩,
    special_crossing h hq hu hv hi ⟨h₁,min_le_right _ _⟩ (half_pos hδ)⟩

end UniqueCFT.Entropy.Sweep.Curve
end
