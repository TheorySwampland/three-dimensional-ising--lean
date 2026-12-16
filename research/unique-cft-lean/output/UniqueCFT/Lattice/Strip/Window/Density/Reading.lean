module

public import UniqueCFT.Lattice.Strip.Window.Density.Triple
public import UniqueCFT.Lattice.Strip.Window.Density.Vector
public import UniqueCFT.Lattice.Strip.Window.Density.Physical
public import UniqueCFT.Lattice.Strip.Window.Interior.Join
public import UniqueCFT.Lattice.Strip.Window.OddsGerm

/-! Simultaneous bounded readings of the two buffered windows and the
remaining exterior. Each is recovered on the original coupled sequence. -/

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

open UniqueCFT.Transfer (germSpace)

abbrev Left (n : ℕ) := (buffers r u v hd hv n).left
abbrev Right (n : ℕ) := (buffers r u v hd hv n).right
abbrev Rest (n : ℕ) := (buffers r u v hd hv n).rest

theorem left_limit :
    Germ.Limit r.measure (limit_law μ) (germSpace μ u.window) (Left r u v hd hv) := by
  have he : Left r u v hd hv = u.windowSites r.limit.1 :=
    funext (Buffer.patches_left r.limit.1 u v hd V hv)
  rw [he]
  apply Germ.limit_of_spin r
  intro f x h
  exact Planar.Patch.window_germ u r h

theorem right_limit :
    Germ.Limit r.measure (limit_law μ) (germSpace μ v.window) (Right r u v hd hv) := by
  have he : Right r u v hd hv = v.windowSites r.limit.1 :=
    funext (Buffer.patches_right r.limit.1 u v hd V hv)
  rw [he]
  apply Germ.limit_of_spin r
  intro f x h
  exact Planar.Patch.window_germ v r h

include hV in
theorem rest_limit :
    Germ.Limit r.measure (limit_law μ) (germSpace μ (u.window ∪ v.window)ᶜ) (Rest r u v hd hv) := by
  have he : Rest r u v hd hv =
      fun n => V n \ (u.windowSites r.limit.1 n ∪ v.windowSites r.limit.1 n) :=
    funext (Buffer.patches_rest r.limit.1 u v hd V hv)
  rw [he]
  have hseam : Narrow.CurveCover (frontier (u.window ∪ v.window)) :=
    (u.window_cover.union v.window_cover).mono ((frontier_union_subset _ _).trans
      (Set.union_subset_union Set.inter_subset_left Set.inter_subset_right))
  apply Germ.limit_of_spin r
  exact hV.limit_compl r hseam (.of_forall fun n i => by
    rw [Finset.mem_union, u.mem_windowSites, v.mem_windowSites, Set.mem_union])

abbrev Cell := Triple (localGerm u.window) (localGerm v.window)
  (localGerm (u.window ∪ v.window)ᶜ)

theorem cell_le : localGerm u.window ⊔ localGerm v.window ⊔ localGerm (u.window ∪ v.window)ᶜ ≤
    (inferInstance : MeasurableSpace TemperedField) :=
  sup_le (sup_le (localGerm_le _) (localGerm_le _)) (localGerm_le _)

def bit (A : Set TemperedField) := A.indicator (fun _ => (1 : ℝ))

theorem bit_bound (A : Set TemperedField) (x : TemperedField) : |bit A x| ≤ 1 := by
  by_cases h : x ∈ A <;> simp [bit, h]

variable {S : ℕ → Finset PlaneSite} {U : Set ℂ} {A : Set TemperedField}

structure Reading (r : UniqueCFT.Transfer.Realization ν p a μ)
    (S : ℕ → Finset PlaneSite) (A : Set TemperedField) where
  finite : ∀ n, Pattern (S n) → ℝ
  bound : ∀ n x, |finite n x| ≤ 1
  measurable : MeasurableSet[globalGerm] A
  limit : TendstoInMeasure (law μ) (fun n ω => finite n (Germ.read r.spin S n ω))
    atTop (bit A ∘ Prod.fst)

theorem exists_reading
    (hs : Germ.Limit r.measure (limit_law μ) (germSpace μ U) S)
    (h : MeasurableSet[localGerm U] A) : Nonempty (Reading r S A) := by
  have hm : Measurable[localGerm U] (bit A) := measurable_const.indicator h
  obtain ⟨f, hf, ht⟩ := Germ.bounded_field_read r hs
    (.of_forall fun n => Finset.Subset.refl (S n)) hm (.of_forall (bit_bound A))
  exact ⟨f, hf, localGerm_le_globalGerm U _ h, ht⟩

namespace Reading

variable {r}

def eval (e : Reading r S A) (n : ℕ) (ω : Coupling.Space) :=
  e.finite n (Germ.read r.spin S n ω)

def scalar (e : Reading r S A) : Scalar μ e.eval where
  value := bit A
  meas n := (measurable_of_finite (e.finite n)).comp (Germ.measurable_read r.measure S n)
  visible := measurable_const.indicator e.measurable
  bound := ⟨1, zero_le_one, .of_forall fun n _ => e.bound n _⟩
  bounded := ⟨1, .of_forall (bit_bound _)⟩
  limit := e.limit

end Reading

end Density


end UniqueCFT.StripWindow
end
