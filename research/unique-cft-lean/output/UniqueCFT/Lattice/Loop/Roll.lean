module

public import UniqueCFT.Lattice.Loop.ArmBudget
public import UniqueCFT.Geometry.LoopRoll

/-! The physical endpoint comparison from the original loop. Its
fixed-cutoff part consists of the finite combination of separated
information readings and one-sided rolling comparisons of caps.
A single vanishing error controls the collars, with no rate required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.AngularProbe

open Filter Set MeasureTheory Real QFTModel.Ising3D Entropy Entropy.Sweep Loop UniqueCFT.Geometry
open scoped Topology

variable {ν : CriticalState} {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω]

/-- Local estimates on a single endpoint, allowing arbitrary vanishing
moduli for both the change of chart and the two repair apertures. -/
structure ShapeLimit (Q : AngularProbe P Ω) (h : LoopData P (planeEntropy ν) (log 2))
    (t : ℕ → ℝ) : Prop where
  upper : VanishingMajorant iteratedTail (Q.law t) (Q.upperPrice (planeEntropy ν) t)
  repair : ∃ K : ℝ, 1 ≤ K ∧ ∀ d ∈ ({K, 2*K} : Set ℝ), ∀ a : RepairAperture P,
    a.angle =ᶠ[atTop] (fun i => d * P.scale i) →
    VanishingMajorant iteratedTail (Q.law t) (Q.repairPrice h a t)
  collar : Q.CollarBound h t

variable {Q : AngularProbe P Ω} {h : LoopData P (planeEntropy ν) (log 2)}
    {t u : ℕ → ℝ} {T k : ℕ → ℕ} {C A q c : ℝ}

theorem ShapeBudget.limit (hg : Q.ShapeBudget h t) : Q.ShapeLimit h t := by
  obtain ⟨K,hK,hb⟩ := hg.repair
  exact ⟨hg.upper.small,⟨K,hK,fun d hd a he => (hb d hd a he).small⟩,hg.collar⟩

theorem ShapeLimit.local_limit (hg : Q.ShapeLimit h t)
    (he : Q.Endpoint T (fun i => pairWork ν (P.scale i)) k t)
    (hw : WorkControl P T A q c (fun i => pairWork ν (P.scale i)))
    (hl : Q.localRadii) (hs : Q.innerSupport)
    (ha : ArmBudget ν P C) (hr : RetainedLimit ν P C t) :
    Q.LocalLimit h t := by
  obtain ⟨_,hK,hb⟩ := hg.repair
  exact he.local_of_arms hw hl hs ha hr hg.upper hK hb

theorem ShapeLimit.original_difference (ht : Q.ShapeLimit h t) (hu : Q.ShapeLimit h u)
    (hc : Tendsto (fun j => (Q.column h (t j)).contact - (Q.column h (u j)).contact)
      atTop (𝓝 0))
    (hp : Collar.Rolls atTop (Q.column h ∘ t) (Q.column h ∘ u))
    (hq : Collar.Rolls atTop (Q.column h ∘ u) (Q.column h ∘ t)) :
    Tendsto (fun ij => Q.original h t ij - Q.original h u ij) iteratedTail (𝓝 0) :=
  ht.collar.collar.difference_of_rolls hu.collar.collar hc hp hq

end UniqueCFT.Selection.AngularProbe
end
