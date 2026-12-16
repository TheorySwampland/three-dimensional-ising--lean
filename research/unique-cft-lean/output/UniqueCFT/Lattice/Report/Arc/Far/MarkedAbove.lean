module

public import UniqueCFT.Lattice.Report.Arc.Far.MarkedVacuum
import Mathlib.Tactic.Linarith
public import UniqueCFT.Lattice.Report.Profile.Result
public import UniqueCFT.Lattice.Report.Null.Power
public import UniqueCFT.Analysis.Rigidity.Arc.Banach

/-! Vacuum coordinate estimate for any two marked levels whose sum
is strictly above a chosen nonnegative threshold. -/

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

theorem marked_above {r : ℝ} (h : Posterior.Solved w a q T) (hq : RegularEnergy w a q)
    (ho : Odd n) (hn : 2 ≤ n)
    (hℓ : StationaryLaw b w a q (Posterior.reverse w a q T) φ ψ ℓ)
    (hs : ∀ d p : ℕ, ∀ i : Site, ∃ N : ℕ, ∀ X : Local B Y,
      FiniteOrder d p (fun k => project b w a q k (((shiftA B Y i - 1)^N) X)))
    (l : B →ₗ[ℝ] ℝ) (hr₀ : 0 ≤ r) (hgap : r < e+d)
    (J : V →ₗ[B] Local B Y) (U : W →ₗ[B] Local B Y) (A : Module.End B V) (E : Module.End B W)
    (hA : b.Small 1 (A - algebraMap ℝ B (Real.exp (-Real.log (n:ℝ)*e)) • LinearMap.id))
    (hE : b.Small 1 (E - algebraMap ℝ B (Real.exp (-Real.log (n:ℝ)*d)) • LinearMap.id))
    (hJ : ∀ v, Posterior.reverse w a q T (J v) - J (A v) ∈ extended b w a q)
    (hU : ∀ u, Posterior.reverse w a q T (U u) - U (E u) ∈ extended b w a q)
    (x : V) (y : W) :
    Beyond r (fun z : Site => l (ℓ (prod B Y (J x) (shiftA B Y z (U y))))) := by
  let _ := inducedGroup V
  let _ := inducedSpace V
  let _ := inducedGroup W
  let _ := inducedSpace W
  obtain ⟨A',ha,hp⟩ := power_control A (Real.exp_pos _) hA
  obtain ⟨E',hb,hr⟩ := power_control E (Real.exp_pos _) hE
  have hz : ∀ F ∈ extended b w a q, meanToMark ℓ F = 0 := by
    intro F hF
    simp [meanToMark,hℓ.kill F hF]
  let J' := J.restrictScalars ℝ
  let U' := U.restrictScalars ℝ
  let G := Profile.table (meanToMark ℓ) (markToMean l) J' U'
  have ht : Rigidity.Profile.Scheme n (Rigidity.Profile.radial (Fin 3))
      (Rigidity.Profile.coupling A' E' (ContinuousLinearEquiv.refl ℝ ℝ)) G := by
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
  let P : (V →L[ℝ] W →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ y).comp (ContinuousLinearMap.apply ℝ (W →L[ℝ] ℝ) x)
  obtain ⟨K,hK,hk⟩ := Profile.far ht (a := e) (e := d) hp hr (vacuum_power n b.order)
    (s := (r+e+d)/2) (by linarith) (by linarith) P
  refine ⟨(r+e+d)/2,by linarith,K,hK,fun z hz => ?_⟩
  have hh := hk z hz
  change ‖Profile.table (meanToMark ℓ) (markToMean l) J' U' z x y‖ ≤ _ at hh
  rw [Profile.table_apply,markToMean_apply] at hh
  exact hh

end UniqueCFT.Report.Arc.Far
end
