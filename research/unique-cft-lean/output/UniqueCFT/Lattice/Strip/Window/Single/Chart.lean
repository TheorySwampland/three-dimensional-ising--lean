module

public import UniqueCFT.Lattice.Strip.Window.PatchFactor
public import UniqueCFT.Lattice.Strip.Window.ScalarCommute
public import UniqueCFT.Lattice.Strip.Window.Variation

/-! A single sample of the critical time-zero plane, split into a
local matrix block and an untouched exterior. The matrix acts on a
function after multiplying by the genuine finite square-root vacuum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D
open scoped Matrix Matrix.Norms.L2Operator

namespace Single

variable {S V : Finset PlaneSite} (ν : CriticalState) (hs : S ⊆ V)

/-- The second argument is trivial, so the draw is a single sample. -/
def table (V : Finset PlaneSite) (x : Pattern V) (_ : Unit) :=
  Entropy.weight (planeLaw ν) x

def vacuum (_hs : S ⊆ V) : FiberSpace (Pattern S) (Pattern (V \ S)) :=
  Fiber.vector fun s t => Real.sqrt (Entropy.weight (planeLaw ν)
    ((Mutual.subsetSplit _hs).symm (s, t)))

theorem vacuum_pos (s : Pattern S) (t : Pattern (V \ S)) :
    0 < vacuum ν hs s t := Real.sqrt_pos.mpr (planeLaw_weight_pos ν _)

theorem row (x : Pattern V) :
    Transfer.row (table ν V) x = Entropy.weight (planeLaw ν) x := by
  simp [Transfer.row, table]

theorem col (x : Unit) : Transfer.col (table ν V) x = 1 := sum_weight _ _

def chart : VacuumChart (table ν V) (vacuum ν hs) where
  e := (Mutual.subsetSplit hs).symm.trans (Equiv.prodUnique _ Unit).symm
  nonzero s t := (vacuum_pos ν hs s t).ne'
  mass s t := by
    rw [row, col, mul_one]
    exact (Real.sq_sqrt (weight_nonneg _ _)).symm

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ : Ω → (PlaneSite → Bool)}

def draw (hσ : MeasurePreserving σ μ (planeLaw ν).toMeasure) (V : Finset PlaneSite) :
    Transfer.Draw μ (table ν V) where
  left ω := readPattern V (σ ω)
  right _ := ()
  measurable f :=
    (measurable_of_finite (fun x => f x ())).comp
      ((show Measurable (readPattern V) from
        Measurable.of_eval fun i => measurable_pi_apply i.val).comp hσ.measurable)
  integral f := by
    let F (x : PlaneSite → Bool) := f (readPattern V x) ()
    have hm : Measurable F := (measurable_of_finite (fun x => f x ())).comp
      (show Measurable (readPattern V) from
        Measurable.of_eval fun i => measurable_pi_apply i.val)
    change (∫ ω, F (σ ω) ∂μ) = _
    rw [← integral_map hσ.measurable.aemeasurable hm.aestronglyMeasurable, hσ.map_eq]
    have h := Transfer.integral_test (planeLaw ν) V ∅ (fun x _ => f x ())
    simpa only [Transfer.pair, Entropy.cylinder_empty, Set.inter_univ, Fintype.sum_unique,
      col, row, one_mul, Entropy.weight] using h

/-- The full operator on a local observable of both records. -/
def act (X : Matrix (Pattern S) (Pattern S) ℝ) (f : Pattern V → ℝ) (z : Pattern V) :=
  Update.scalar (chart ν hs) X (fun x _ => f x) z ()

theorem act_split (X : Matrix (Pattern S) (Pattern S) ℝ) (f : Pattern V → ℝ)
    (s : Pattern S) (t : Pattern (V \ S)) :
    act ν hs X f ((Mutual.subsetSplit hs).symm (s, t)) =
      (X *ᵥ (fun i => f ((Mutual.subsetSplit hs).symm (i, t)) * vacuum ν hs i t)) s /
        vacuum ν hs s t := by
  have he : (chart ν hs).e.symm ((Mutual.subsetSplit hs).symm (s, t), ()) =
      (s, t) := (chart ν hs).e.symm_apply_apply (s, t)
  simp only [act, Update.scalar, he]
  rfl

/-- Vacuum insertion in the normalization used by the lattice transfer. -/
theorem act_vacuum (X : Matrix (Pattern S) (Pattern S) ℝ) (s : Pattern S) (t : Pattern (V \ S)) :
    act ν hs X (fun _ => 1) ((Mutual.subsetSplit hs).symm (s, t)) =
      (X *ᵥ (fun i => vacuum ν hs i t)) s / vacuum ν hs s t := by
  simp only [act_split, one_mul]

theorem act_mul (X Y : Matrix (Pattern S) (Pattern S) ℝ) (f : Pattern V → ℝ) :
    act ν hs (X * Y) f = act ν hs X (act ν hs Y f) := by
  funext z
  rw [act, Update.scalar_mul]
  rfl

end Single

end UniqueCFT.StripWindow
end
