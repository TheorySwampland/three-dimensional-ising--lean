module

public import UniqueCFT.Model.Loop.RadialCut
public import UniqueCFT.Model.Loop.RegularDense
public import UniqueCFT.Model.Loop.Thin
public import UniqueCFT.Geometry.Collar.LargeHull
public import UniqueCFT.Lattice.Collar.GuardSeam
import Mathlib.Tactic.Linarith

/-! Transfer of the actual two guarded wings. The width threshold
is uniform in the initial physical radius. Every fixed positive
thickness retains a nonempty interval of auxiliary disk radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Pulse Entropy.Sweep Entropy.Sweep.Curve GNS.Spectrum
open Geometry.Collar.Band Set Metric Narrow Filter Real
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {v ξ : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p ξ μ}
    {hR : IsWightmanReconstruction μ R}
    (h : FixedArmLimit hμ hR α v) (hα : 0 < α)

include h hα

theorem guarded_wings {s r t η u a : ℝ} (g : Sector t u)
    (w : Valid s r t η) (ha : 0 < a) (hr : 2*a < r) (hs : r-a/8 ≤ s)
    (hf : ∀ ρ ∈ levels a, 64*ρ ≤ u*r ∧ 64*ρ ≤ η*r) :
    Transfers (planeEntropy ν) (exp ∘ v) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (base s r t η)
        (Geometry.Collar.Band.openWing s r t η false)
        (Geometry.Collar.Band.openWing s r t η true) := by
  have he : ExactUnions (planeNet (completedGround hμ hR).net) (base s r t η)
      (Geometry.Collar.Band.openWing s r t η false)
      (Geometry.Collar.Band.openWing s r t η true) :=
    ⟨h.guard_exact w,h.guard_side_exact w false,h.guard_side_exact w true,h.guard_both_exact w⟩
  apply h.regular_dense hα w.windows w.base_curve (w.wing_curve false) (w.wing_curve true)
    he ha (show a < (1+1/128)*a by linarith only [ha])
  apply radial_regular h g ha hr (isOpen_ball (x := (0:ℂ)) (ε := r))
    (fun _ hk => large_disk_shrink w.pos hk)
    (fun _ hz _ => by simpa only [mem_ball,dist_zero_right] using hz)
  intro ρ hρ
  have hm := g.make_size w (by linarith only [hs,hρ.1,ha]) (ha.trans_le hρ.1)
    (hf ρ hρ).1 (hf ρ hρ).2
  exact hm.guard_cut h ha hρ hs w.guard_seam

theorem guard_transfer : GuardTransfer hμ hR v := by
  intro t η ht hη hl hu
  have hp : 0 < 1-t^2 := by nlinarith only [ht.1,ht.2]
  have g : Sector t (√(1-t^2)) :=
    ⟨ht.1,sqrt_pos.mpr hp,by rw [sq_sqrt hp.le]; ring⟩
  filter_upwards [g.guard_radius hη,self_mem_nhdsWithin] with x hh (hx : 0 < x) s hs
  obtain ⟨a,ha,hr,hs',hf⟩ := hh s hs
  have hw : Valid s ((1+x)*s) t η := ⟨hs,by linarith only [mul_pos hx hs],hη,hl,hu⟩
  exact h.guarded_wings hα g hw ha hr hs' hf

end UniqueCFT.FixedArmLimit
end
