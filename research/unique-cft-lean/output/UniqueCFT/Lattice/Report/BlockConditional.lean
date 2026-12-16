module

public import UniqueCFT.Lattice.Report.Brook
public import UniqueCFT.Lattice.Report.Condition

/-! The conditional law of a finite cell region, with finitely many
exterior letters fixed. Brook's formula is applied only to probabilities
computed in the actual infinite-volume table law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Instrument

open MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical

variable {I A : Type} [DecidableEq I] {s t : Finset I}

/-- Place a prescribed interior configuration in an exterior table. -/
def overwrite (s : Finset I) (a : I → A) (y : ↥s → A) (j : I) :=
  if h : j ∈ s then y ⟨j,h⟩ else a j

@[simp] theorem overwrite_val (a : I → A) (y : ↥s → A) (j : ↥s) :
    overwrite s a y j.val = y j := by simp [overwrite, j.property]

variable [Fintype A] (K : I → Instrument A) (ν : ProbabilityMeasure SpinConfiguration)

def blockLaw (s t : Finset I) (a : I → A) : Law (↥s → A) :=
  conditioned K ν t a (array fun j : ↥s => K j.val)

/-- All coordinates needed to recover the block law. -/
def finiteEntry (s t : Finset I) (a : I → A) (z : Brook.Entry ↥s A) :=
  (conditioned K ν (t ∪ s.erase z.1.val) (overwrite s a z.2.1) (K z.1.val)).mass z.2.2

theorem finiteEntry_positive (s t : Finset I) (a : I → A) :
    Brook.Positive (finiteEntry K ν s t a) := fun _ => Law.positive _ _

theorem block_product (hd : Disjoint t s) (a : I → A) (i : ↥s) (y : ↥s → A) (b : A)
    (σ : SpinConfiguration) :
    likelihood K t a σ * ((array fun j : ↥s => K j.val).kernel σ).mass (Function.update y i b) =
      likelihood K (t ∪ s.erase i.val) (overwrite s a y) σ * ((K i.val).kernel σ).mass b := by
  let w := overwrite s a y
  let u := overwrite s a (Function.update y i b)
  have hs : ((array fun j : ↥s => K j.val).kernel σ).mass (Function.update y i b) =
      likelihood K s u σ := by
    rw [likelihood, ← Finset.prod_coe_sort]
    exact Finset.prod_congr rfl fun j _ => congrArg ((K j.val).kernel σ).mass
      (overwrite_val _ _ _).symm
  have ht : likelihood K t a σ = likelihood K t w σ := by
    refine Finset.prod_congr rfl fun j hj => congrArg ((K j).kernel σ).mass ?_
    simp [w, overwrite, Finset.disjoint_left.mp hd hj]
  have he : likelihood K s u σ = likelihood K (s.erase i.val) w σ *
      ((K i.val).kernel σ).mass b := by
    rw [likelihood, ← Finset.prod_erase_mul _ _ i.property]
    have hu : u i.val = b := (overwrite_val _ _ i).trans (Function.update_self _ _ _)
    rw [hu]
    apply congrArg (· * ((K i.val).kernel σ).mass b)
    refine Finset.prod_congr rfl fun j hj => congrArg ((K j).kernel σ).mass ?_
    obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
    exact (overwrite_val _ _ ⟨j,hj⟩).trans
      ((Function.update_of_ne (fun h => hne (congrArg Subtype.val h)) _ _).trans
        (overwrite_val a y ⟨j,hj⟩).symm)
  rw [hs, he, ht, ← mul_assoc]
  exact congrArg (· * ((K i.val).kernel σ).mass b)
    (Finset.prod_union (hd.mono_right (Finset.erase_subset _ _))).symm

theorem block_compatible (hd : Disjoint t s) (a : I → A) :
    Brook.Compatible (blockLaw K ν s t a) (finiteEntry K ν s t a) := by
  intro i y b
  let u := t ∪ s.erase i.val
  let w := overwrite s a y
  have he (c : A) : (blockLaw K ν s t a).mass (Function.update y i c) =
      (∫ σ, likelihood K u w σ * ((K i.val).kernel σ).mass c ∂ν.toMeasure) /
        (∫ σ, likelihood K t a σ ∂ν.toMeasure) := by
    apply congrArg (· / ∫ σ, likelihood K t a σ ∂ν.toMeasure)
    exact integral_congr_ae (Filter.Eventually.of_forall (block_product K hd a i y c))
  have h := he (y i)
  rw [Function.update_eq_self] at h
  rw [he, h, div_div_div_cancel_right₀ (likelihood_integral_pos K ν t a).ne']
  simp only [finiteEntry, conditioned]
  rw [div_div_div_cancel_right₀ (likelihood_integral_pos K ν (t ∪ s.erase i.val)
    (overwrite s a y)).ne']

theorem block_reconstruction (hd : Disjoint t s) (a : I → A) (anchor : ↥s → A) :
    Brook.law (finiteEntry K ν s t a) (finiteEntry_positive K ν s t a) anchor =
      blockLaw K ν s t a :=
  (block_compatible K ν hd a).law_eq _ _

end UniqueCFT.Report.Instrument
end
