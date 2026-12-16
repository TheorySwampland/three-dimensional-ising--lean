module

public import UniqueCFT.Lattice.Strip.Window.Density.Gram

/-! A common Gram approximation for every test on an arbitrary
exhausting sequence of finite observations of the actual critical law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D Likelihood Coupling

namespace Density

set_option synthInstance.maxSize 512

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ) (u v : Planar.Patch)
    (hd : Disjoint (closure u.window) (closure v.window))
    {V : ℕ → Finset PlaneSite} (hv : ∀ n, u.windowSites r.limit.1 n ∪ v.windowSites r.limit.1 n ⊆ V n)
    (hV : Germ.Exhausts a V)

open UniqueCFT.Transfer (germSpace bulkMap)
open Fiber


namespace Expansion

variable {r u v hd hv} {m : ℕ} (t : Expansion r u v hd hv m)

theorem conditional (i j : Fin m) (n : ℕ) (z : Coupling.Space × Coupling.Space) :
    let L := (apparatus r u v hd hv hV).coupled
    L.conditional n (H t n) i j (F t n j) ((L.draw n).left z) ((L.draw n).right z) =
      (t i).mean (t j) n (readPattern (u.ringSites r.limit.1 n) (sample r n z.1),
        readPattern (v.ringSites r.limit.1 n) (sample r n z.2)) *
      ((t j).sideL n z.1 * (t j).sideR n z.2) :=
  congrArg ((t i).mean (t j) n
    (readPattern (u.ringSites r.limit.1 n) (sample r n z.1),
      readPattern (v.ringSites r.limit.1 n) (sample r n z.2)) * ·) ((t j).observable hV n z)

theorem right (i j : Fin m) :
    let L := (apparatus r u v hd hv hV).coupled
    ∃ y : Germ.Plane μ, Tendsto (fun n => (L.draw n).lift
      (L.conditional n (H t n) i j (F t n j))) atTop (𝓝 (injection μ y)) := by
  obtain ⟨⟨f⟩, ⟨g⟩⟩ := (t j).multipliers hV
  obtain ⟨G, hg⟩ := (t i).mean_strong (t j)
  let L := (apparatus r u v hd hv hV).coupled
  refine f.product g hg ?_
  intro n
  filter_upwards [(L.draw n).lift_ae (L.conditional n (H t n) i j (F t n j)),
    (t i).meanVector_ae (t j) n] with z hz hz'
  rw [hz, hz', mul_comm]
  exact conditional hV t i j n z

end Expansion

theorem approximation :
    let L := apparatus r u v hd hv hV
    ∀ δ : ℝ, 0 < δ → Nonempty (DensityApproximation L.model (StrongApproximation L.compare) δ) := by
  intro L δ hδ
  obtain ⟨m, t, he⟩ := expansion r u v hd hv hV hδ
  choose x hx using fun i => (t i).left hV
  choose y hy using fun i j => Expansion.right hV t i j
  exact ⟨L.coupled.approximation (Expansion.H t) (Expansion.F t) x y hx hy he⟩

end Density


end UniqueCFT.StripWindow
end
