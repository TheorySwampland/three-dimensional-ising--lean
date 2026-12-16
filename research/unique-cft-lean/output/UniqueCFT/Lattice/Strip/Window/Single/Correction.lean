module

public import UniqueCFT.Lattice.Strip.Window.Single.Chart
public import UniqueCFT.Lattice.Strip.Window.Eventual
import Mathlib.Tactic.Ring

/-! The vacuum amplitude and the retained record for a local
single-copy patch. The matrix support may contain extra sites on
either side of the reference ring. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D
open scoped Matrix Matrix.Norms.L2Operator

namespace Single

variable {S V : Finset PlaneSite} (ν : CriticalState) (hs : S ⊆ V) (s : Patch S)

theorem kept_union (hs : S ⊆ V) : (S \ s.sites) ∪ (V \ S) = V \ s.sites := by
  have h := s.inside
  ext i
  grind

def kept (hs : S ⊆ V) : (s.Fixed × Pattern (V \ S)) ≃ Pattern (V \ s.sites) :=
  (split (disjoint_sdiff_self_right.mono_left Finset.sdiff_subset) (kept_union s hs)).symm

theorem kept_read (x : PlaneSite → Bool) :
    kept s hs (Update.retained s.divide (chart ν hs) (readPattern V x) ()) =
      readPattern (V \ s.sites) x :=
  (kept s hs).apply_symm_apply (readPattern (V \ s.sites) x)

theorem split_read (x : PlaneSite → Bool) :
    (Update.block s.divide (chart ν hs)).symm (readPattern V x, ()) =
      ((kept s hs).symm (readPattern (V \ s.sites) x), readPattern s.sites x) := rfl

theorem block_split (d : s.Fixed × Pattern (V \ S)) (i : Pattern s.sites) :
    (Update.block s.divide (chart ν hs) (d, i)).1 =
      (Mutual.subsetSplit (s.inside.trans hs)).symm (i, kept s hs d) := by
  let k := Mutual.subsetSplit (s.inside.trans hs)
  let z := k.symm (i, kept s hs d)
  let x := Mixing.extendSpin V z
  have hx : readPattern V x = z := by
    funext j
    simp [readPattern, x, Mixing.extendSpin, j.property]
  have he : (readPattern s.sites x, readPattern (V \ s.sites) x) = (i, kept s hs d) :=
    (congrArg k hx).trans (k.apply_symm_apply _)
  have hh := split_read ν hs s x
  rw [hx, (Prod.mk.inj he).1, (Prod.mk.inj he).2, Equiv.symm_apply_apply] at hh
  exact congrArg Prod.fst ((Update.block s.divide (chart ν hs)).eq_symm_apply.mp
    hh.symm)

theorem retained_mass (d : s.Fixed × Pattern (V \ S)) :
    (∑ i, Update.amplitude s.divide (vacuum ν hs) d i ^ 2) =
      Entropy.weight (planeLaw ν) (kept s hs d) := by
  apply Eq.trans _ (Transfer.col_pair (planeLaw ν) s.sites (kept s hs d))
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (chart ν hs).mass (s.divide.symm (i, d.1)) d.2
  rw [row, col, mul_one] at h
  have h' : Update.amplitude s.divide (vacuum ν hs) d i ^ 2 =
      Entropy.weight (planeLaw ν) (Update.block s.divide (chart ν hs) (d, i)).1 := h.symm
  rw [h', block_split, Entropy.weight, Mutual.subsetSplit, cylinder_split_symm]
  rfl

theorem correction_read (x : PlaneSite → Bool) :
    Update.correction s.divide (s.prob ν) (chart ν hs) (readPattern V x) () =
      Real.sqrt ((Likelihood.ratio (planeLaw ν) s.sites s.ring
        ((V \ s.sites) \ s.ring) x)⁻¹) := by
  let a := readPattern V x
  let d := Update.retained s.divide (chart ν hs) a ()
  let w := (chart ν hs).e.symm (a, ())
  have hmass : vacuum ν hs w.1 w.2 ^ 2 = Entropy.weight (planeLaw ν) a := by
    have h := (chart ν hs).mass w.1 w.2
    rw [row, col, mul_one] at h
    simp only [w, Prod.mk.eta, Equiv.apply_symm_apply] at h
    exact h.symm
  have hprob : s.ring ⊆ V \ s.sites := s.outside.trans (sdiff_le_sdiff_right hs)
  have he : (Update.correction s.divide (s.prob ν) (chart ν hs) a ()) ^ 2 =
      (Likelihood.ratio (planeLaw ν) s.sites s.ring ((V \ s.sites) \ s.ring) x)⁻¹ := by
    change (Update.root s.divide (s.prob ν) w.1 * Update.scale s.divide (vacuum ν hs) d /
      vacuum ν hs w.1 w.2) ^ 2 = _
    rw [div_pow, mul_pow, Update.root, Real.sq_sqrt (s.prob_pos ν _ _).le,
      Update.scale_sq, retained_mass, hmass, Likelihood.ratio, inv_div,
      Finset.union_sdiff_of_subset hprob,
      Likelihood.given_eq_pinned (positive_planeLaw ν) s.sites s.ring,
      Likelihood.given, Finset.union_sdiff_of_subset (s.inside.trans hs), div_div_eq_mul_div]
    have hk : kept s hs d = readPattern (V \ s.sites) x := kept_read ν hs s x
    rw [hk]
    rfl
  rw [← he]
  exact (Real.sqrt_sq (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (vacuum_pos ν hs _ _).le)).symm

end Single

end UniqueCFT.StripWindow
end
