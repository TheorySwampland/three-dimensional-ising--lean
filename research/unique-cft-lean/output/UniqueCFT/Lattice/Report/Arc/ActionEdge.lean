module

public import UniqueCFT.Lattice.Report.Arc.ActionLimit
public import UniqueCFT.Lattice.Report.Arc.EdgeLimit
import Mathlib.Tactic.Abel

/-! Exchange the finite posterior response against the vacuum
functional before passing to infinite sums. A compact radial cutoff
is used on both scales, so no conditional series is split apart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type}

open Filter TensorProduct
open scoped Topology

variable {ℓ : Local B Y →ₗ[B] B} {V : Local B Y}

variable {R : Module.End B (Local B Y)} {U : Site → Local B Y → Local B Y}
    {I J X : Local B Y} {n : ℕ} {φ ψ : Y → Y}

theorem response_of_edge (hn : 2 ≤ n) (h : Susceptible ℓ V) (hR : ∀ F, ℓ (R F) = ℓ F)
    (hU : ∀ z, ℓ (U z J) = 0) (l : B →ₗ[ℝ] ℝ)
    (hb : Tendsto (fun j => l (ℓ (X -
      balance n R U V I J (taper hn j 0)
        (cellWeight (show 0 < n by omega) (taper hn (j+1) 0))))) atTop (𝓝 0))
    (he : Tendsto (fun j => markToMean l
      (edgeTerms (meanToMark ℓ) R V I (taper hn j 0) (taper hn (j+1) 0)
        (show 0 < n by omega) J)) atTop (𝓝 0)) :
    l (ℓ X) = h.action l J - h.action l (R J) := by
  have hu (z) : meanToMark ℓ (U z J) = 0 := by rw [meanToMark,LinearMap.comp_apply,hU,map_zero]
  have ht := (h.taper_limit l hn J).comp (tendsto_add_atTop_nat 1)
  have hs := (hb.add he).add (ht.sub (h.taper_limit l hn (R J)))
  rw [zero_add,zero_add] at hs
  refine tendsto_nhds_unique tendsto_const_nhds (hs.congr fun j => ?_)
  simp only [Function.comp_apply,←edge_eq (meanToMark ℓ) R U V I J _ _ _ hu,
    map_sub,map_add,markToMean_apply,hR]
  abel

theorem response_of_density [FiniteDimensional ℝ B] {a : Y}
    (hn : 2 ≤ n) (ho : Odd n) (hs : SymmetricRows R ℓ φ ψ)
    (h : Susceptible ℓ V) (hv : ScalarDensity ℓ φ ψ V) (hi : ScalarDensity ℓ φ ψ I)
    (hT : RapidZero a (transported n R V I - V))
    (hU : ∀ z, ℓ (U z J) = 0)
    (hg : SpatialBound n (meanToMark ℓ) (R J) ℓ φ ψ)
    (hh : MeanContinuous ℓ)
    (hb : ∀ u : B →ₗ[ℝ] ℝ, ∀ p : ℕ, Tendsto (fun j => gauge p (coefficient u (X -
      balance n R U V I J (taper hn j 0)
        (cellWeight (show 0 < n by omega) (taper hn (j+1) 0))))) atTop (𝓝 0))
    (l : B →ₗ[ℝ] ℝ) :
    l (ℓ X) = h.action l J - h.action l (R J) :=
  response_of_edge hn h hs.invariant hU l (hh.limit hb l)
    (edge_limit_of_rapid hn ho hs hv hi hT hg (markToMean l))

end UniqueCFT.Report.Arc
end
