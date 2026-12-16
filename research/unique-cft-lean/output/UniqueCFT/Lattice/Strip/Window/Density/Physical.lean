module

public import UniqueCFT.Lattice.Strip.Window.Density.Scalar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The physical scalar density on the complete spin observation converges
in measure to a bounded plane measurement. The inverse square bound is
uniform on every atom of each sufficiently fine lattice. -/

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

abbrev buffers := Buffer.patches r.limit.1 u v hd V hv

abbrev d (n : ℕ) (x : PlaneSite → Bool) :=
  let b := buffers r u v hd hv n
  (b.model ν).D (b.label x) (Buffer.core (Buffer.pair r.limit.1 u v hd n) x)

theorem d_sq (n : ℕ) (x : PlaneSite → Bool) :
    d r u v hd hv n x ^ 2 =
      ratio (planeLaw ν) (u.ringSites r.limit.1 n) ∅ (v.ringSites r.limit.1 n) x *
      ratio (planeLaw ν) (u.coreSites r.limit.1 n) (u.ringSites r.limit.1 n)
        (u.outerSites r.limit.1 V n) x *
      ratio (planeLaw ν) (v.coreSites r.limit.1 n) (v.ringSites r.limit.1 n)
        (v.outerSites r.limit.1 (fun j => V j \ u.coreSites r.limit.1 j) n) x := by
  unfold d buffers
  dsimp only
  rw [Buffer.density_sq, Buffer.patches_left, Buffer.patches_right, ratio_empty]
  rfl

include hV in
theorem physical :
    Nonempty (Scalar μ (fun n ω => d r u v hd hv n (sample r n ω))) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ x, 1 ≤ C * d r u v hd hv n x ^ 2 := by
  obtain ⟨f⟩ := ring_ratio r u v hd
  obtain ⟨g⟩ := u.field_ratio r hV
  obtain ⟨j⟩ := masked_ratio r u v hV
  constructor
  · refine ⟨((((Scalar.of_ratio (r := r) f).mul (Scalar.of_ratio (r := r) g)).mul
      (Scalar.of_ratio (r := r) j)).sqrt).of_eq ?_⟩
    funext n z
    rw [← d_sq r u v hd hv, Real.sqrt_sq]
    exact (buffers r u v hd hv n).density_nonneg ν _ _
  · refine ⟨f.C * g.C * j.C,
      mul_pos (mul_pos (zero_lt_one.trans_le f.one) (zero_lt_one.trans_le g.one))
        (zero_lt_one.trans_le j.one), ?_⟩
    filter_upwards [f.bound, g.bound, j.bound] with n hf hg hj
    intro x
    rw [d_sq]
    exact (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (hf ∅ x).1 (hg (u.ringSites r.limit.1 n) x).1)
      (hj (v.ringSites r.limit.1 n) x).1).trans_eq (by ring)

end Density


end UniqueCFT.StripWindow
end
