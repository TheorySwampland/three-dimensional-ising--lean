module

public import UniqueCFT.Lattice.Reserve.Germ

/-!
# Finite families of mutually exclusive local events

Each induction step takes a disk inside the update region and preserves
an open annulus for later steps. Null intersections with exterior records
are tested successively in these disjoint regions.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open Set MeasureTheory Metric QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

namespace Reserve

variable {μ : FieldLaw} {U V : Set ℂ} {s t : Set TemperedField}

theorem Visible.mono (h : Visible μ U s) (hu : U ⊆ V) : Visible μ V s :=
  fun x hx => h x (localGerm_mono (Set.compl_subset_compl.mpr hu) x hx)

theorem Visible.inter (hs : Visible μ U s) (ht : Visible μ V t)
    (hu : MeasurableSet[localGerm U] s) (hd : U ⊆ Vᶜ)
    {W : Set ℂ} (huW : U ⊆ W) (hvW : V ⊆ W) : Visible μ W (s ∩ t) := by
  intro x hx h
  apply hs.mono huW x hx
  rw [← Set.inter_assoc] at h
  have hx' := localGerm_mono (Set.compl_subset_compl.mpr hvW) x hx
  exact ht _ (hx'.inter (localGerm_mono hd _ hu)) h

private theorem exists_room (hU : (interior U).Nonempty) :
    ∃ (z : ℂ) (R : ℝ) (W : Set ℂ), 0 < R ∧ ball z R ⊆ U ∧ W ⊆ U ∧
      W ⊆ (ball z R)ᶜ ∧ (interior W).Nonempty := by
  obtain ⟨z, hz⟩ := hU
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let W := ball z r \ closedBall z (r / 4)
  have hw : IsOpen W := isOpen_ball.sdiff isClosed_closedBall
  refine ⟨z, r / 4, W, by positivity, (ball_subset_ball (by linarith : r / 4 ≤ r)).trans hsub,
    (Set.sdiff_subset).trans hsub, fun _ hx h => hx.2 (ball_subset_closedBall h), ?_⟩
  rw [hw.interior_eq]
  have hd : dist (z + ((r / 2 : ℝ) : ℂ)) z = r / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]
  exact ⟨_, mem_ball.mpr (hd.trans_lt (by linarith)),
    fun h => (not_le.mpr (by linarith : r / 4 < r / 2))
      (hd.symm.trans_le (mem_closedBall.mp h))⟩

theorem exists_family (split : ∀ (z : ℂ) (R : ℝ), 0 < R →
    ∃ s : Set TemperedField, MeasurableSet[localGerm (ball z R)] s ∧
      Visible μ (ball z R) s ∧ Visible μ (ball z R) sᶜ)
    (hU : (interior U).Nonempty) (n : ℕ) :
    ∃ s : Fin n → Set TemperedField, (∀ i, MeasurableSet[localGerm U] (s i)) ∧
      (∀ i j, i ≠ j → Disjoint (s i) (s j)) ∧ ∀ i, Visible μ U (s i) := by
  induction n generalizing U with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨z, R, W, hR, hB, hW, hd, hw⟩ := exists_room hU
    obtain ⟨A, hA, h₁, h₂⟩ := split z R hR
    obtain ⟨s, hs, he, hv⟩ := ih hw
    let y : Fin (n + 1) → Set TemperedField := Fin.cons A (fun i => s i ∩ Aᶜ)
    refine ⟨y, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact localGerm_mono hB A hA
      | succ j =>
        exact (localGerm_mono hW _ (hs j)).inter (localGerm_mono hB _ hA.compl)
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (hij rfl).elim
      · exact Set.disjoint_left.mpr fun _ hx hy => hy.2 hx
      · exact Set.disjoint_left.mpr fun _ hx hy => hx.2 hy
      · rename_i i j
        exact (he i j (fun e => hij (congrArg Fin.succ e))).mono
          Set.inter_subset_left Set.inter_subset_left
    · intro i
      cases i using Fin.cases with
      | zero => exact h₁.mono hB
      | succ j => exact (hv j).inter h₂ (hs j) hd hW hB

end Reserve

/-- All local events are observable in the ambient region V. Each one
retains positive probability given every nonnull exterior record of U. -/
theorem exists_reserve_of_nontrivial {ν : CriticalState} {p : NormalizationTest}
    {a : ℕ → ℝ} {μ : FieldLaw} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hn : Reserve.NontrivialGerm μ) {V U : Set ℂ} (hUV : U ⊆ V)
    (hU : (interior U).Nonempty) (n : ℕ) :
    ∃ s : Fin n → Set TemperedField, (∀ i, MeasurableSet[localGerm V] (s i)) ∧
      (∀ i j, i ≠ j → Disjoint (s i) (s j)) ∧
      ∀ i t, MeasurableSet[localGerm Uᶜ] t → μ.toMeasure (t ∩ s i) = 0 → μ.toMeasure t = 0 := by
  obtain ⟨s, hs, hd, hv⟩ := Reserve.exists_family
    (fun z _ hr => Reserve.exists_split hμ hn z hr) hU n
  exact ⟨s, fun i => localGerm_mono hUV _ (hs i), hd, hv⟩

end UniqueCFT.Coupling

end
