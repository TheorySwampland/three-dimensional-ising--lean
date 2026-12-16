module

public import UniqueCFT.Lattice.Report.Polymer.Joint
import Mathlib.Tactic.Ring

/-! Exponential stability of a finite physical output under any
change of its fixed exterior. This is uniform on the perturbation
ball and will also apply to exterior mixtures. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open scoped Classical Topology

variable {A X Y Z W : Type} {p i : Site} {J I S T : Finset Site} {n m : ℕ}
  {r t C D K L : ℝ}

variable {H : Site → Type} [∀ i, Fintype (H i)] {a b : Site → A} {u v : HiddenState H}

variable {ι : Type} {U V : Finset ι}

variable {w : Density A H} {G : ι → Gate A H}

theorem Controlled.gap {f : (Site → A) → ℂ} (h : Controlled r f C) (hr : 1 < r)
    (o : A) (he : ∀ i ∈ around 0 m, a i = b i) :
    ‖f a - f b‖ ≤ 4*C*(1/r)^m := by
  have hh : Radial.cut o m a = Radial.cut o m b := by
    unfold Radial.cut
    exact congrArg _ (funext fun j => he _ j.property)
  have hb := h.cut_estimate hr o m b
  rw [← hh,norm_sub_rev] at hb
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (h.cut_estimate hr o m a) hb).trans_eq (by ring))

theorem Gate.boundary [Fintype A] (o : A) (h : Density.Reference w J)
    (hs : Density.Supported S w) (hl : Gate.Light G U) (hv : Gate.Valid G U)
    (hj : around 0 m ⊆ J) (g : A → H 0 → ℂ) (hk : 0 ≤ K) (hg : ∀ a y, ‖g a y‖ ≤ K)
    (a : Site → A) (u v : HiddenState H) :
    ‖(w * active G U).observation J g a u - (w * active G U).observation J g a v‖ ≤
      4*(budget*(radius^8*K))*(1/radius)^m := by
  let T := S ∪ union G U
  let R := augment A H J T
  let b : A × Patch H T := (o,fun j => u j.val)
  have h₀ : (0:Site) ∈ J := hj (mem_around.mpr (by
    rw [sub_self,ConstructiveQFT.Model.Ising3D.ScalingLimit.latticeRadius_eq_zero.mpr rfl]
    exact Nat.zero_le _))
  have hb := (R.bound b u h hs hl hv h₀).reading (zero_le_one.trans radius_gt.le) u
    (fun e => g e.1) hk (fun e => hg e.1)
  have he : ∀ i ∈ around 0 m, encode J T a u u i = encode J T a u v i := by
    intro i hi
    simp [encode,hj hi]
  have ht : Density.Supported T (w * active G U) := hs.product (active_supported G U)
  rw [← augmented_read ht h₀ g a u v,← augmented_read ht h₀ g a u u]
  exact hb.gap radius_gt b he

end UniqueCFT.Report.Polymer
end
