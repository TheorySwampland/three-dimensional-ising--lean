module

public import UniqueCFT.Entropy.Transfer.Insertion
public import UniqueCFT.Lattice.Record.Overlap
public import UniqueCFT.Lattice.Mixing.Test
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A bounded local matrix insertion in a finite Gibbs box

The long record Z may contain the entire upper exterior. A cut allows
the scalar insertion to retain just its boundary part Y and a plane strip.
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

def wave (m : Pattern M) (z : Pattern Z) (v : Pattern V) : Pattern U → ℝ :=
  fun u => shellAmplitude L.pins p m z u v

theorem wave_pos (hZ : Z ⊆ upper n) (m : Pattern M) (z : Pattern Z) (v : Pattern V) :
    ∀ u, 0 < L.wave p m z v u := fun u => L.shellAmplitude_pos p m hZ z u v

/-- The paired-shell quotient is unchanged by arbitrary alterations
outside the observed strip and the two small shell labels. -/
theorem wave_congr (hZ : Z ⊆ upper n) (hc : ShellCut L H)
    {m m' : Pattern M} {z z' t t' : Pattern Z} (v v' : Pattern V)
    (hl : H.label m z = H.label m' z') (hr : H.label m t = H.label m' t') :
    insertion B (L.wave p m z v) (L.wave p m t v) =
      insertion B (L.wave p m' z' v') (L.wave p m' t' v') :=
  insertion_congr B (L.wave_pos p hZ _ _ _) (L.wave_pos p hZ _ _ _)
    (L.wave_pos p hZ _ _ _) (L.wave_pos p hZ _ _ _)
    (fun i j => hc.amplitude_switch hZ hl p i j v v')
    (fun i j => hc.amplitude_switch hZ hr p i j v v')

theorem full_factors (hZ : Z ⊆ upper n) (hc : ShellCut L H) :
    Nonempty (L.LeftFactors p H.strip Z) := by
  apply exists_one_sided_factors
  · exact fun _ _ _ => L.shellAmplitude_pos p _ hZ _ _ _
  intro i j he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  have h : H.label i.1 i.2 = H.label j.1 j.2 :=
    Prod.ext h₁ (congrArg (restrictPattern H.shell) h₂)
  exact hc.amplitude_switch hZ h p

theorem wave_multiple {he : E ⊆ M} (F : L.LeftFactors p he Z)
    (m : Pattern M) (z : Pattern Z) (v : Pattern V) :
    ∃ d : ℝ, 0 < d ∧ L.wave p m z v = d • F.left (restrictPattern he m, z) := by
  refine ⟨F.coeff (m,z) * F.right (m,z) v,
    mul_pos (F.coeff_pos _) (F.right_pos _ _), funext fun u => ?_⟩
  exact (F.factor (m,z) u v).trans (by simp only [id_eq, Pi.smul_apply, smul_eq_mul]; ring)

theorem wave_bound (hZ : Z ⊆ upper n) (hc : ShellCut L H) (ho : BackgroundBound Z L.ends C)
    (m : Pattern M) (z t : Pattern Z) (v : Pattern V) :
    |insertion B (L.wave p m z v) (L.wave p m t v)| ≤ C ^ 2 * ‖B‖ := by
  obtain ⟨F⟩ := L.full_factors p hZ hc
  obtain ⟨c, hc', he⟩ := L.wave_multiple p F m z v
  obtain ⟨d, hd, hf⟩ := L.wave_multiple p F m t v
  rw [he, hf, insertion_scale B hc'.ne' hd.ne']
  let i := (restrictPattern H.strip m, z, t)
  exact insertion_le B (F.left_unit _) (F.left_unit _) (F.pair_dot_pos i)
    (L.left_overlap p F hZ ho i)

def proxy (Z : Finset ↥(box n)) (σ : BoxConfig n) :=
  insertion B (L.wave p (readPlane n M σ) (readPattern Z σ) (readPlane n V σ))
    (L.wave p (readPlane n M σ) (readPattern Z (reverse n σ)) (readPlane n V σ))

theorem proxy_local (hZ : Z ⊆ upper n) (hc : ShellCut L H) :
    SpinLocal (shellSupport (H.strip.trans L.middle_sub) Y) (L.proxy p B Z) := by
  intro σ τ he
  have h : readShell E Y σ = readShell E Y τ :=
    (readShell_local (H.strip.trans L.middle_sub) Y (readShell E Y τ) σ τ he).mpr rfl
  have hp := congrArg Prod.fst h
  have h₁ := congrArg (fun x => x.2.1) h
  have h₂ := congrArg (fun x => x.2.2) h
  exact L.wave_congr p B hZ hc _ _ (Prod.ext hp h₁) (Prod.ext hp h₂)

theorem proxy_bound (hZ : Z ⊆ upper n) (hc : ShellCut L H) (ho : BackgroundBound Z L.ends C)
    (σ : BoxConfig n) : |L.proxy p B Z σ| ≤ C ^ 2 * ‖B‖ :=
  L.wave_bound p B hZ hc ho _ _ _ _

end UniqueCFT.Record.Layout
end
