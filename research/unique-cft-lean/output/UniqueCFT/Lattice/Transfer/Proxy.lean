module

public import UniqueCFT.Lattice.Transfer.Probe
public import UniqueCFT.Lattice.Transfer.BoxAverage

/-!
# Exact replacement of a finite plane matrix in every distant upper pairing
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Record.Layout

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Entropy Entropy.Transfer Entropy.Mutual Mixing
open scoped Classical Matrix.Norms.L2Operator

variable {n : ℕ} {k U V M E : Finset PlaneSite} {Z Y : Finset ↥(box n)}
    {H : Screen M E Z Y} {C : ℝ} (L : Layout n k U V M) (p : Pattern k)
    (B : Matrix (Pattern U) (Pattern U) ℝ)

def vacuumValue (σ : BoxConfig n) : ℝ :=
  vacuumAction B (fun u => planePinnedTable L.pins p u (readPlane n V σ) (readPlane n M σ))
    (readPlane n U σ)

theorem proxy_sum (hZ : Z ⊆ upper n) (m : Pattern M) (v : Pattern V) (z : Pattern Z) :
    ∑ t : Pattern Z, ∑ u : Pattern U, pairedMass L.pins p m z t u v *
      (vacuumAction B (fun w => planePinnedTable L.pins p w v m) u -
        insertion B (L.wave p m z v) (L.wave p m t v)) = 0 := by
  simp_rw [← L.shellAmplitude_mul p m hZ]
  exact insertion_pair B (fun w => planePinnedTable L.pins p w v m)
    (fun t : Pattern Z => L.wave p m t v) (L.wave_pos p hZ m z v)
    (fun t => L.wave_pos p hZ m t v) (fun u => L.table_pos p u v m)
    (fun u => L.sum_shellAmplitude p m u v Z)

theorem proxy_pairing (hZ : Z ⊆ upper n) (G : BoxConfig n → ℝ) (lg : SpinLocal Z G) :
    boxAverage L.pins p (fun σ => L.vacuumValue p B σ * G σ) =
      boxAverage L.pins p (fun σ => L.proxy p B Z σ * G σ) := by
  obtain ⟨g, rfl⟩ := lg.exists_test
  apply sub_eq_zero.mp
  rw [← boxAverage_sub]
  simp_rw [← sub_mul]
  let f (m : Pattern M) (v : Pattern V) (z t : Pattern Z) (u : Pattern U) :=
    (vacuumAction B (fun w => planePinnedTable L.pins p w v m) u -
      insertion B (L.wave p m z v) (L.wave p m t v)) * g z
  refine (boxAverage_paired L.pins p f).trans ?_
  refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun v _ =>
    Finset.sum_eq_zero fun z _ => ?_
  simp only [f, ← mul_assoc, ← Finset.sum_mul]
  rw [L.proxy_sum p B hZ, zero_mul]

theorem exists_proxy (hZ : Z ⊆ upper n) (hc : ShellCut L H) (ho : BackgroundBound Z L.ends C) :
    ∃ W : BoxConfig n → ℝ, SpinLocal (shellSupport (H.strip.trans L.middle_sub) Y) W ∧
      (∀ σ, |W σ| ≤ C ^ 2 * ‖B‖) ∧
      ∀ G : BoxConfig n → ℝ, SpinLocal Z G →
        boxAverage L.pins p (fun σ => L.vacuumValue p B σ * G σ) =
          boxAverage L.pins p (fun σ => W σ * G σ) :=
  ⟨L.proxy p B Z, L.proxy_local p B hZ hc, L.proxy_bound p B hZ hc ho, L.proxy_pairing p B hZ⟩

end UniqueCFT.Record.Layout
end
