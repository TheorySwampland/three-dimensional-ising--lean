module

public import UniqueCFT.Lattice.Planar.Mixed.Tail

/-!
# Mixed entries on the intervening record

A corrected update on the first quantum core turns a compressed
observable into multiplication. It commutes with every smaller update
in the distant quantum region, hence its symbol only uses the remaining
record. Neither the reference window nor the classical part needs to
be separated from the boundary of the first core.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open MeasureTheory Coupling Narrow Set PulseWord.Algebra
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    {U W V Y : Set ℂ} {u : Patch} {T : Op (Space globalGerm μ.toMeasure)}
    (h : PlanePartition U W V) (ht : T ∈ (D.mixed V W).commutant)

include hμ h ht

theorem mixed_entry (hU : U ⊆ u.core) (hY : u.window ⊆ Yᶜ) (hv : Y ⊆ V)
    (ho : IsOpen Y) (hc : CurveCover (frontier Y))
    {b c : Op (Space globalGerm μ.toMeasure)}
    (hb : b ∈ readings globalGerm (localGerm Yᶜ) μ.toMeasure)
    (hd : c ∈ readings globalGerm (localGerm Yᶜ) μ.toMeasure) :
    D.update u * b * T * (c * D.update u) ∈ (D.correction u).stage (localGerm Yᶜ) := by
  let H := D.correction u
  let Q := D.update u
  let X := Q * b * T * (c * Q)
  have hqq : Q * Q = Q := H.starProjection.1
  have hl : Q * X = X := by
    unfold X
    rw [← mul_assoc Q, ← mul_assoc Q, ← mul_assoc Q, hqq]
  have hr : X * Q = X := by
    unfold X
    rw [mul_assoc, mul_assoc c, hqq]
  have hloc : diagonal μ u.coreᶜ ≤ D.mixed V W :=
    (diagonal_mono μ (compl_subset_compl.mpr hU)).trans (D.diagonal_complement hμ h.swap)
  have hx : ∀ Z ∈ readings globalGerm (localGerm u.coreᶜ) μ.toMeasure, Commute Z X := by
    intro Z hZ
    have hy : Commute Z T :=
      VonNeumannAlgebra.mem_commutant_iff.mp ht _ (hloc (reading_diagonal _ hZ))
    have hQ : Commute Z Q := H.commutes le_rfl hZ
    exact ((hQ.mul_right (readings_commute _ hZ _ hb)).mul_right hy).mul_right
      ((readings_commute _ hZ _ hd).mul_right hQ)
  obtain ⟨hg, hK, he⟩ := H.recognize hl hr hx
  change X ∈ H.stage (localGerm Yᶜ)
  rw [he]
  refine mul_mem (mul_mem_stage H _ _ (D.ignore_open hμ (hg.mono H.sub) hK ?_ ho hc)) H.mem_stage
  intro j hj
  have hsub : j.window ⊆ Y := subset_closure.trans hj
  have hsep : Disjoint u.window j.window :=
    disjoint_left.mpr fun _ hu hj => hY hu (hsub hj)
  have hQ : Commute Q (D.update j) :=
    D.update_commute (D.split (ν := ν) hμ) hμ u j hsep
  have hM : ∀ d ∈ readings globalGerm (localGerm Yᶜ) μ.toMeasure, Commute d (D.update j) :=
    fun _ hd => (D.correction j).commutes (localGerm_mono
      (compl_subset_compl.mpr (j.inside.trans hsub))) hd
  have hT : Commute (D.update j) T :=
    VonNeumannAlgebra.mem_commutant_iff.mp ht _ (le_join_left _ _
      (D.update_mem (i := j) (hj.trans hv)))
  have hX : Commute (D.update j) X :=
    ((hQ.symm.mul_right (hM b hb).symm).mul_right hT).mul_right
      ((hM c hd).symm.mul_right hQ.symm)
  rw [he] at hX
  have hjoint : lpMeas ℂ ℂ globalGerm 2 μ.toMeasure ≤
      lpMeas ℂ ℂ (localGerm Yᶜ ⊔ localGerm u.coreᶜ) 2 μ.toMeasure := by
    rw [sup_comm]
    exact (((D.split (ν := ν) hμ).plane u).mono le_rfl (localGerm_mono (u.inside.trans hY))).lpMeas_le
      (localGerm_le _) (localGerm_le_globalGerm _) (localGerm_le_globalGerm _)
  exact (D.correction j).measurable_of_commutes
    (H.commutes_of_compressed (localGerm_le_globalGerm _) hjoint
      hM (mul_commutes_readings (hg.mono H.sub) hK) hQ hX)

theorem mixed_stage (hU : U ⊆ u.core) (hY : u.window ⊆ Yᶜ) (hv : Y ⊆ V)
    (ho : IsOpen Y) (hc : CurveCover (frontier Y)) :
    T ∈ (D.correction u).stage (localGerm Yᶜ) := by
  have hjoint : lpMeas ℂ ℂ globalGerm 2 μ.toMeasure ≤
      lpMeas ℂ ℂ (localGerm Yᶜ ⊔ localGerm u.coreᶜ) 2 μ.toMeasure := by
    rw [sup_comm]
    exact (((D.split (ν := ν) hμ).plane u).mono le_rfl (localGerm_mono (u.inside.trans hY))).lpMeas_le
      (localGerm_le _) (localGerm_le_globalGerm _) (localGerm_le_globalGerm _)
  exact (D.correction u).mem_stage_of_compressed (localGerm_le_globalGerm _) hjoint
    fun _ hb _ hd => D.mixed_entry hμ h ht hU hY hv ho hc hb hd

end UniqueCFT.Entropy.Planar.Records
end
