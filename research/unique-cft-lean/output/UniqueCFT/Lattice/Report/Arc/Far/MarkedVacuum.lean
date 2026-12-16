module

public import UniqueCFT.Lattice.Report.Arc.Far.VacuumDecay
public import UniqueCFT.Lattice.Report.Profile.Result
public import UniqueCFT.Lattice.Report.Null.Power
public import UniqueCFT.Analysis.Rigidity.Arc.Banach

/-! Fourth-power decay in the actual resampled table. The only
position regularity used is the finite-order estimate on sufficiently
high differences. The two marker norms can be chosen independently. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Radial Resampling
open Rigidity.Arc (inducedGroup inducedSpace)
open scoped TensorProduct Classical

variable {B Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B] [Fintype Y]
    {b : Null.Base B} {w : Weight} {a : Y} {q : B ⊗[ℝ] Space Y}
    {n : ℕ} {T : Reading b n Y} {φ ψ : Y → Y}
    {ℓ : Local B Y →ₗ[B] B} {e d : ℝ}
    {V W : Type} [AddCommGroup V] [Module ℝ V] [Module B V] [IsScalarTower ℝ B V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] [Module B W]
    [IsScalarTower ℝ B W] [FiniteDimensional ℝ W]

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

theorem marked_four (h : Posterior.Solved w a q T) (hq : RegularEnergy w a q)
    (ho : Odd n) (hn : 2 ≤ n)
    (hℓ : StationaryLaw b w a q (Posterior.reverse w a q T) φ ψ ℓ)
    (hs : ∀ d p : ℕ, ∀ i : Site, ∃ N : ℕ, ∀ X : Local B Y,
      FiniteOrder d p (fun k => project b w a q k (((shiftA B Y i - 1)^N) X)))
    (l : B →ₗ[ℝ] ℝ) (he : 1 < e) (hd : 3 ≤ d)
    (J : V →ₗ[B] Local B Y) (U : W →ₗ[B] Local B Y) (A : Module.End B V) (E : Module.End B W)
    (hA : b.Small 1 (A - algebraMap ℝ B (Real.exp (-Real.log (n:ℝ)*e)) • LinearMap.id))
    (hE : b.Small 1 (E - algebraMap ℝ B (Real.exp (-Real.log (n:ℝ)*d)) • LinearMap.id))
    (hJ : ∀ v, Posterior.reverse w a q T (J v) - J (A v) ∈ extended b w a q)
    (hU : ∀ u, Posterior.reverse w a q T (U u) - U (E u) ∈ extended b w a q)
    (x : V) (y : W) :
    Beyond 4 (fun z : Site => l (ℓ (prod B Y (J x) (shiftA B Y z (U y))))) := by
  let _ := inducedGroup V
  let _ := inducedSpace V
  let _ := inducedGroup W
  let _ := inducedSpace W
  obtain ⟨A',ha,hp⟩ := power_control A (Real.exp_pos _) hA
  obtain ⟨E',hb,hr⟩ := power_control E (Real.exp_pos _) hE
  have hz : ∀ F ∈ extended b w a q, meanToMark ℓ F = 0 := by
    intro F hF
    simp [meanToMark,hℓ.kill F hF]
  refine vacuum_four (ℓ := ℓ) (J := J.restrictScalars ℝ) (U := U.restrictScalars ℝ)
    (n := n) (p := b.order) (A := A') (E := E') l he hd hp hr ?_ x y
  refine Profile.table_scheme h hq ho hn hℓ.meanContinuous.scalar hz hs ?_ ?_ ?_
  · intro X
    rw [markToMean_apply,hℓ.invariant,markToMean_apply]
    rfl
  · intro v
    rw [ha]
    exact hJ v
  intro u
  rw [hb]
  exact hU u

end UniqueCFT.Report.Arc.Far
end
