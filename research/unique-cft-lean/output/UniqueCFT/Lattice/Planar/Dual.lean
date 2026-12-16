module

public import UniqueCFT.Entropy.Planar.Dual.Support
public import UniqueCFT.Lattice.Planar.Regular
public import UniqueCFT.Lattice.Planar.Exterior
public import UniqueCFT.Lattice.Planar.Tail

/-! Approximate Haag duality for the actual plane. Commutation with the
exterior fixes the entries of the operator in a corrected window. They
are bounded multipliers; all remote updates leave them unchanged, so
tail localization puts their symbols in the window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open MeasureTheory Coupling Set
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (u : Patch) {A : Set ℂ} (hA : closure A ⊆ u.core)

include hμ hA

theorem compressed_entry {T : Op (Space globalGerm μ.toMeasure)}
    (ht : T ∈ (D.net (closure A)ᶜ).commutant)
    {b c : Op (Space globalGerm μ.toMeasure)}
    (hb : b ∈ readings globalGerm (localGerm u.window) μ.toMeasure)
    (hc : c ∈ readings globalGerm (localGerm u.window) μ.toMeasure) :
    D.update u * b * T * (c * D.update u) ∈ D.system.stage u := by
  let h := D.correction u
  let Q := D.update u
  let X := Q * b * T * (c * Q)
  have hqq : Q * Q = Q := h.starProjection.1
  have hl : Q * X = X := by
    unfold X
    rw [← mul_assoc Q, ← mul_assoc Q, ← mul_assoc Q, hqq]
  have hr : X * Q = X := by
    unfold X
    rw [mul_assoc, mul_assoc c, hqq]
  have hx : ∀ Y ∈ readings globalGerm (localGerm u.coreᶜ) μ.toMeasure, Commute Y X := by
    intro Y hY
    have hy : Commute Y T :=
      VonNeumannAlgebra.mem_commutant_iff.mp ht _ (D.exterior hμ u hA hY)
    have hQ : Commute Y Q := h.commutes le_rfl hY
    exact ((hQ.mul_right (readings_commute _ hY _ hb)).mul_right hy).mul_right
      ((readings_commute _ hY _ hc).mul_right hQ)
  obtain ⟨hg, hK, he⟩ := h.recognize hl hr hx
  change X ∈ h.stage (localGerm u.window)
  rw [he]
  refine mul_mem (mul_mem_stage h _ _ (u.tail_complex (ν := ν) hμ hK ?_)) h.mem_stage
  intro j hj
  have hs := D.split (ν := ν) hμ
  have hd : Disjoint u.window j.window :=
    disjoint_left.mpr fun _ hi hj' => hj (subset_closure hj') (subset_closure hi)
  have hQ : Commute Q (D.update j) := D.update_commute hs hμ u j hd
  have hY : ∀ d ∈ readings globalGerm (localGerm u.window) μ.toMeasure,
      Commute d (D.update j) := fun _ hd' =>
    (D.correction j).commutes (localGerm_mono (disjoint_left.mp (hd.mono_right j.inside))) hd'
  have hB : closure j.window ⊆ (closure A)ᶜ :=
    hj.trans (compl_subset_compl.mpr (hA.trans (u.inside.trans subset_closure)))
  have hT : Commute (D.update j) T :=
    VonNeumannAlgebra.mem_commutant_iff.mp ht _ (D.update_mem hB)
  have hX : Commute (D.update j) X :=
    ((hQ.symm.mul_right (hY b hb).symm).mul_right hT).mul_right
      ((hY c hc).symm.mul_right hQ.symm)
  rw [he] at hX
  exact (D.correction j).measurable_of_commutes
    (h.commutes_of_compressed (localGerm_le_globalGerm _) (D.joined hs u)
      hY (mul_commutes_readings (hg.mono h.sub) hK) hQ hX)

/-- Any operator commuting with the open exterior of a closed set
belongs to the stage of each patch whose core contains that set. -/
theorem dual : (D.net (closure A)ᶜ).commutant ≤ D.system.stage u := by
  intro T hT
  exact (D.correction u).mem_stage_of_compressed (localGerm_le_globalGerm _)
    (D.joined (D.split (ν := ν) hμ) u) fun _ hb _ hc => D.compressed_entry hμ u hA hT hb hc

end UniqueCFT.Entropy.Planar.Records
end
