module

public import UniqueCFT.Lattice.Strip.Window.Keep.Actual
public import UniqueCFT.Lattice.PlaneRecordMultiply

/-! Outside the quantum part of a mixed window, each copy is read
from the untouched spins and the measured label. Combining those
records before multiplication preserves the finite label projections. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Mixed

open Entropy Filter MeasureTheory QFTModel.Ising3D Likelihood
open Kosaki Mutual
open scoped Topology

set_option synthInstance.maxSize 1024

private def restore {V S A L : Finset PlaneSite} (h : A ∪ L = S)
    (x : Pattern (V \ S)) (l : Pattern L) : Pattern (V \ A) :=
  fun i => if hi : i.val ∈ L then l ⟨i.val,hi⟩ else
    x ⟨i.val,Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp i.property).1,fun he =>
      hi ((Finset.mem_union.mp (h.symm ▸ he)).resolve_left
        (Finset.mem_sdiff.mp i.property).2)⟩⟩

private theorem restore_read {V S A L : Finset PlaneSite} (h : A ∪ L = S)
    (x : PlaneSite → Bool) :
    restore h (readPattern (V \ S) x) (readPattern L x) = readPattern (V \ A) x := by
  funext i
  unfold restore
  split <;> rfl

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ) {P : ℕ → Pair}
    (b : ∀ n, Buffer (P n)) (hV : Germ.Exhausts a (fun n => (b n).volume))
    {A L B R : ℕ → Finset PlaneSite} (ha : ∀ n, Disjoint (A n) (L n))
    (hb : ∀ n, Disjoint (B n) (R n)) (hS : ∀ n, A n ∪ L n = (P n).first)
    (hT : ∀ n, B n ∪ R n = (P n).second)

set_option maxHeartbeats 600000 in
theorem label_multiply (u v : Option Planar.Patch)
    (hu : Side.Fits u r.limit.1 (fun n => (b n).volume \ A n))
    (hv : Side.Fits v r.limit.1 (fun n => (b n).volume \ B n))
    {f g : TemperedField → ℝ}
    (hf : Measurable[Coupling.localGerm (Side.window u)] f)
    (hg : Measurable[Coupling.localGerm (Side.window v)] g)
    (hfb : ∀ᵐ x ∂μ.toMeasure, |f x| ≤ 1) (hgb : ∀ᵐ x ∂μ.toMeasure, |g x| ≤ 1)
    {y : Germ.Plane μ →L[ℝ] Germ.Plane μ} (hy : Germ.Reads f g y) :
    (Germ.actual r b hV).LabelAction
      (fun n => regroup (split (ha n) (hS n)) (split (hb n) (hT n))) y := by
  have h₁ (n) : A n ⊆ (P n).first := by rw [← hS]; exact Finset.subset_union_left
  have h₂ (n) : B n ⊆ (P n).second := by rw [← hT]; exact Finset.subset_union_left
  let Q : ℕ → Pair := fun n => ⟨A n,B n,(P n).disjoint.mono (h₁ n) (h₂ n)⟩
  let c := Germ.smallBuffer (P := Q) b h₁ h₂
  let e := fun n => regroup (split (ha n) (hS n)) (split (hb n) (hT n))
  let H (n) (z : (b n).Off × Pattern (L n) × Pattern (R n)) : (c n).Off :=
    (restore (hS n) z.1.1 z.2.1,restore (hT n) z.1.2 z.2.2)
  have he (n) (x : (PlaneSite → Bool) × (PlaneSite → Bool)) :
      H n ((b n).observeLabel (e n) x) = (c n).observeOff x := by
    exact Prod.ext (restore_read (V := (b n).volume) (hS n) x.1)
      (restore_read (V := (b n).volume) (hT n) x.2)
  obtain ⟨m,hm,ht⟩ := Germ.off_limit r c
    (Germ.limit_of_spin r (germ_regionSites r (Side.bounded_window u) (Side.cover_window u)))
    (Germ.limit_of_spin r (germ_regionSites r (Side.bounded_window v) (Side.cover_window v)))
    hu.region hv.region hf hg hfb hgb
  let M := Germ.actual r b hV
  refine M.labelAction_multiply e (fun n z => m n (H n z)) (fun n _ => hm n _)
    (g := fun z => f z.1.1 * g z.2.1) ?_ hy
  exact ht.congr_left fun n => .of_forall fun z =>
    congrArg (m n) (he n (observations M.copies n z)).symm

end UniqueCFT.StripWindow.Mixed
end
