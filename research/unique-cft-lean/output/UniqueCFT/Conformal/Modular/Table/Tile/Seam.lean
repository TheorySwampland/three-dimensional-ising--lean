module

public import UniqueCFT.Conformal.Modular.Table.Tile.Expense
public import UniqueCFT.Entropy.Pulse.Mount
import UniqueCFT.Conformal.Strict.Result

/-! The terminal disk, the remainder arm and the unmodified first
segment recover the cut of the full long path. One finite joint loss
supplies the exact relative commutant by strictness. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table.Tile

open Geometry.Wedge Geometry.Pulse Entropy.Pulse Entropy.PulseWord Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {R h τ k : ℝ} {u : Frames N Ω h τ k}
    {P X : VonNeumannAlgebra H}

/-- Domain of the transported terminal disk. -/
def finish (R h τ k : ℝ) (p : Path) :=
  railFrame R '' (transport h τ k p '' disk R)

/-- Domain of the remaining right arm. -/
def onward (R h τ k : ℝ) (p q : Path) :=
  railFrame R '' (transport h τ k p '' pathArm R h τ k true q)

theorem open_finish (R h τ k : ℝ) (p : Path) : IsOpen (finish R h τ k p) :=
  isOpen_railFrame _ (transport_open _ _ _ _ (isOpen_disk R))

theorem open_onward (R h τ k : ℝ) (p q : Path) : IsOpen (onward R h τ k p q) :=
  isOpen_railFrame _ (transport_open _ _ _ _ (isOpen_pathArm _ _ _ _ _ _))

variable (V : RailMotion N Ω R) (d : DiskSeam u R) (v : Vacuum Ω)
include V

theorem finish_eq (u : Frames N Ω h τ k) (p : Path) :
    N.alg (finish R h τ k p) = conjugate (V.op * u.op p) (N.alg (disk R)) := by
  rw [finish, conjugate_mul, u.image _ _ (isOpen_disk _),
    V.image _ (transport_open _ _ _ _ (isOpen_disk _))]

theorem onward_eq (u : Frames N Ω h τ k) (p q : Path) :
    N.alg (onward R h τ k p q) =
      conjugate (V.op * u.op p) (N.alg (pathArm R h τ k true q)) := by
  rw [onward, conjugate_mul, u.image _ _ (isOpen_pathArm _ _ _ _ _ _),
    V.image _ (transport_open _ _ _ _ (isOpen_pathArm _ _ _ _ _ _))]

include d

theorem body_eq (p : Path) :
    wholeTube N R h τ k p =
      conjugate (V.op * u.op p) (join (N.alg (disk R)) (N.alg (pathArm R h τ k false p))) := by
  rw [V.whole_eq, d.cuts.tube, conjugate_mul]

theorem onward_join (p q : Path) :
    join (wholeTube N R h τ k p) (N.alg (onward R h τ k p q)) =
      wholeTube N R h τ k (p ++ q) := by
  rw [V.whole_eq, V.whole_eq (p ++ q), d.cuts.right_join,
    onward_eq V u, conjugate_mul, ← conjugate_join, join_assoc]

include v

theorem charge_finish (p q : Path) :
    chargeAt Ω (N.alg (finish R h τ k p)) (wholeTube N R h τ k p)
      (N.alg (onward R h τ k p q)) = full N Ω R h τ k p q := by
  rw [finish_eq V u, body_eq V d, onward_eq V u, chargeAt_fixed _ v.unit (DiskSeam.fixes V u p)]
  rfl

theorem cut_of_seam {p q : Path} (hf : full N Ω R h τ k p q ≠ ⊤)
    (hx : Approximable X) (he : (wholeTube N R h τ k (p ++ q)).commutant = join P X) :
    Cut Ω P X (wholeTube N R h τ k p) (N.alg (finish R h τ k p))
      (N.alg (onward R h τ k p q)) := by
  have ha : Apart (wholeTube N R h τ k p) (N.alg (onward R h τ k p q)) := by
    rw [body_eq V d, onward_eq V u]
    exact ((d.cuts.dr q).join_left (d.cuts.lr p q)).conjugate _
  have ht : (spatialGain Ω).test (N.alg (onward R h τ k p q)) := by
    rw [onward_eq V u]
    simpa only [DiskSeam.fixes V u p] using
      spatial_test_conjugate (V.op * u.op p) (d.cuts.test_right q)
  have hd : N.alg (finish R h τ k p) ≤ wholeTube N R h τ k p := by
    rw [finish_eq V u, body_eq V d]
    exact conjugate_mono _ (le_join_left _ _)
  have hr : Removable Ω (N.alg (finish R h τ k p)) (N.alg (onward R h τ k p q)) := by
    rw [finish_eq V u, onward_eq V u]
    exact (d.removable true q).conjugate _ (DiskSeam.fixes V u p)
  rw [← charge_finish V d v p q] at hf
  exact ⟨hd, ha, ht, hx, by rw [Algebra.cap, onward_join V d, he],
    hr.closed v (spatialRepresents v.unit) hd ha ht hf, hf⟩

end UniqueCFT.Modular.Table.Tile
end
