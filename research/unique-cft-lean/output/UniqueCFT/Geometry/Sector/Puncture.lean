module

public import UniqueCFT.Geometry.Sector.Region

/-!
# The exterior of a truncated cone with finitely many null tips removed

Use strict spacelike separation from each fixed tip. On the exterior,
this removes precisely its closed past.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Wedge RayCut

def exterior (A : ℝ) : Set Point :=
  {p | A < depth 0 p ∧ height 0 p < 0}

def tip (B z : ℝ) : Point := (-B, B*z, B*z^2)

def punctured (A B : ℝ) (Z : Finset ℝ) : Set Point :=
  {p | p ∈ exterior A ∧ ∀ z ∈ Z, spacelike p (tip B z)}

@[simp] theorem punctured_empty (A B : ℝ) :
    punctured A B ∅ = exterior A := by
  ext p
  simp [punctured]

theorem isOpen_exterior {A : ℝ} (ha : 0 < A) : IsOpen (exterior A) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have h : Continuous (depth 0) := continuous_const.sub continuous_fst
  exact Filter.inter_mem (h.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hp.1))
    ((height_continuous (ha.trans hp.1)).preimage_mem_nhds (Iio_mem_nhds hp.2))

theorem isOpen_punctured {A : ℝ} (ha : 0 < A) (B : ℝ) (Z : Finset ℝ) :
    IsOpen (punctured A B Z) := by
  classical
  induction Z using Finset.induction_on with
  | empty => simpa using isOpen_exterior ha
  | @insert z Z _ ih =>
    have e : punctured A B (insert z Z) =
        punctured A B Z ∩ {p | spacelike p (tip B z)} := by
      ext p
      simp only [punctured, Set.mem_ofPred_eq, Finset.forall_mem_insert, Set.mem_inter_iff]
      tauto
    rw [e]
    exact ih.inter (isOpen_lt continuous_const (by fun_prop))

end UniqueCFT.Geometry.Sector
end
