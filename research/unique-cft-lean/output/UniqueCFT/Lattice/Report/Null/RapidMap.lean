module

public import UniqueCFT.Lattice.Report.Null.Baire
public import UniqueCFT.Lattice.Report.Null.Ascent
public import UniqueCFT.Lattice.Report.Null.Extension
import Mathlib.Tactic.Positivity

/-! A continuous linear operator on localized readings preserves
rapid sequences, also after scalar extension and for rectangular
real components. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open TensorProduct
open scoped Classical TensorProduct NNReal

variable {Y Z A : Type} [CommRing A] [Algebra ℝ A]

local instance (priority := high) (Y : Type) : TopologicalSpace ↥(localized Y) := localTopology Y

theorem continuous_of_gauge (F : ↥(localized Y) →ₗ[ℝ] ↥(localized Z))
    (h : ∀ p : ℕ, ∃ q : ℕ, ∃ C : ℝ, ∀ x, gauge p (F x) ≤ C * gauge q x) :
    Continuous F := by
  apply WithSeminorms.continuous_of_isBounded (local_withSeminorms Y)
    (local_withSeminorms Z)
  refine Seminorm.IsBounded.of_real fun p => ?_
  obtain ⟨q,C,hc⟩ := h p
  exact ⟨{q},C,fun x => by simpa only [Finset.sup_singleton] using hc x⟩

theorem gauge_of_continuous {F : ↥(localized Y) →ₗ[ℝ] ↥(localized Z)}
    (h : Continuous F) (p : ℕ) :
    ∃ q : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, gauge p (F x) ≤ C * gauge q x := by
  have hp := (local_withSeminorms Z).continuous_seminorm p
  obtain ⟨s,C,_,hc⟩ := Seminorm.bound_of_continuous (local_withSeminorms Y)
    ((gauge p).comp F) (hp.comp h)
  have hs : s.sup (gauge (Y := Y)) ≤ gauge (s.sup id) :=
    Finset.sup_le fun n hn f => gauge_mono f (Finset.le_sup (f := id) hn)
  refine ⟨s.sup id,C,C.property,fun x => ?_⟩
  exact (hc x).trans (mul_le_mul_of_nonneg_left (hs x) C.property)

theorem continuous_preserves {F : ↥(localized Y) →ₗ[ℝ] ↥(localized Z)}
    (h : Continuous F) {u : ℕ → ↥(localized Y)} (hu : u ∈ fast Y) :
    (fun n => F (u n)) ∈ fast Z := by
  intro d p
  obtain ⟨q,C,hC,hc⟩ := gauge_of_continuous h p
  obtain ⟨B,hB,hb⟩ := hu d q
  refine ⟨C*B,mul_nonneg hC hB,fun k z => ?_⟩
  have ht : 0 < (1+(k:ℝ))^d := by positivity
  have hw : gauge q (u k) ≤ B / (1+(k:ℝ))^d :=
    gauge_le _ _ (by positivity) fun t => (le_div_iff₀' ht).mpr (hb k t)
  refine (mul_le_mul_of_nonneg_left ((gauge_bound p _ z).trans (hc (u k))) ht.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀' ht).mp hw) hC

def entryMap {E G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup G] [Module ℝ G]
    (R : A ⊗[ℝ] E →ₗ[A] A ⊗[ℝ] G) (c : A) (l : A →ₗ[ℝ] ℝ) : E →ₗ[ℝ] G :=
  (coefficient l).comp ((R.restrictScalars ℝ).comp (TensorProduct.mk ℝ A E c))

theorem ContinuousRows.preserves [FiniteDimensional ℝ A]
    {R : Module.End A (A ⊗[ℝ] ↥(localized Y))} (h : ContinuousRows R) :
    ((localRapid Y).tensor A).Preserves (fun _ => R) := by
  intro u hu
  refine ((localRapid Y).tensor_iff A).mpr fun l => ?_
  let b := Module.finBasis ℝ A
  let g := fun i k => coefficient (b.coord i) (u k)
  have hg (i) : g i ∈ fast Y := ((localRapid Y).tensor_iff A).mp hu (b.coord i)
  have he : (fun k => coefficient l (R (u k))) =
      ∑ i, fun k => entryMap R (b i) l (g i k) := by
    funext k
    conv_lhs => rw [←reassemble b (u k)]
    simp only [map_sum,Finset.sum_apply]
    rfl
  rw [he]
  exact (fast Y).sum_mem fun i _ =>
    continuous_preserves (F := entryMap R (b i) l) (h (b i) l) (hg i)

end UniqueCFT.Report.Null
end
