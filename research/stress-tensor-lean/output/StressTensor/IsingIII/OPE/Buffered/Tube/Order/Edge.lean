module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Relative.Main

/-! The relative complex variable ranges in a forward or backward
tube according to the insertion order. Near zero displacement the
existing gaps stay strictly interior, even as the old word moves. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open Filter QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.Foundation.Tube
open QFTInfra.WightmanAxiom
open scoped Topology

variable {n : ℕ}

/-- Imaginary displacements allowed by the new adjacent gap. -/
def edgeCone (b : Bool) : Set (Point 2) := {y | side b • y ∈ openFutureCone 2}

theorem open_edgeCone (b : Bool) : IsOpen (edgeCone b) := by
  have ho : IsOpen (openFutureCone 2) := by
    rw [show openFutureCone 2 = {y | InOpenForwardCone 2 y} from
      Set.ext IsingI.openFutureCone_iff]
    exact isOpen_inOpenForwardCone 2
  change IsOpen ((fun y : Point 2 => side b • y) ⁻¹' openFutureCone 2)
  exact ho.preimage (show Continuous (fun y : Point 2 => side b • y) by fun_prop)

theorem cone_edgeCone (b : Bool) : IsCone (edgeCone b) := by
  intro y hy t ht
  change side b • y ∈ openFutureCone 2 at hy
  change side b • (t • y) ∈ openFutureCone 2
  rw [smul_comm, IsingI.openFutureCone_iff]
  exact inOpenForwardCone_smul 2 t ht _ ((IsingI.openFutureCone_iff _).mp hy)

/-- Insert a complex displacement immediately before or after its base point. -/
def insertComplex (b : Bool) (i : Fin n) (z : Position n) (u : Fin 3 → ℂ) : Position (n+1) :=
  (slot b i).insertNth (z i + u) z

theorem insertComplex_diff (b : Bool) (i : Fin n) :
    Differentiable ℂ (fun q : Position n × (Fin 3 → ℂ) => insertComplex b i q.1 q.2) := by
  apply differentiable_pi.mpr
  intro j
  cases j using Fin.succAboveCases (slot b i) with
  | x =>
    simp only [insertComplex, Fin.insertNth_apply_same]
    fun_prop
  | p j =>
    simp only [insertComplex, Fin.insertNth_apply_succAbove]
    fun_prop

theorem insertComplex_add_real_iff (b : Bool) (i : Fin n) (z : Position n) (u : Fin 3 → ℂ)
    (x : Point 2) :
    insertComplex b i z (u + SCV.realEmbed x) ∈ forwardTube 2 (n+1) ↔
      insertComplex b i z u ∈ forwardTube 2 (n+1) := by
  have h : (fun j k => (insertComplex b i z (u + SCV.realEmbed x) j k).im) =
      fun j k => (insertComplex b i z u j k).im := by
    funext j k
    cases j using Fin.succAboveCases (slot b i) with
    | x => simp [insertComplex, SCV.realEmbed]
    | p j => simp only [insertComplex, Fin.insertNth_apply_succAbove]
  simp only [IsingI.forwardTube_eq, forwardTube_eq_imPreimage, Set.mem_ofPred_eq, h]

private def jump (j : Fin n) (z : Position n) : Point 2 :=
  if h : j.val = 0 then fun k => (z j k).im
  else fun k => (z j k).im - (z ⟨j.val - 1, by omega⟩ k).im

private theorem tube_iff_jump (z : Position n) :
    z ∈ forwardTube 2 n ↔ ∀ j, InOpenForwardCone 2 (jump j z) := by
  simp only [IsingI.forwardTube_eq, forwardTube_eq_imPreimage, Set.mem_ofPred_eq, ForwardConeAbs]
  apply forall_congr'
  intro j
  by_cases hj : j.val = 0 <;> simp [jump, hj]

private theorem jump_cont (j : Fin n) : Continuous (jump j) := by
  by_cases hj : j.val = 0
  · unfold jump
    simp only [dite_eq_left hj]
    fun_prop
  · unfold jump
    simp only [dite_eq_right hj]
    fun_prop

private theorem insertComplex_zero (b : Bool) (i : Fin n) (z : Position n) (j : Fin (n+1)) :
    insertComplex b i z 0 j = z (i.predAbove j) := by
  by_cases hj : j = slot b i
  · subst j
    cases b <;> simp [insertComplex, slot]
  have h : (slot b i).succAbove (i.predAbove j) = j := by
    cases b
    · exact Fin.succAbove_predAbove hj
    · exact Fin.succ_succAbove_predAbove hj
  conv_lhs => rw [← h]
  exact Fin.insertNth_apply_succAbove _ _ _ _

private theorem predAbove_val (i : Fin n) (j : Fin (n+1)) :
    (i.predAbove j).val = if j.val ≤ i.val then j.val else j.val - 1 := by
  unfold Fin.predAbove
  split
  · rename_i h
    rw [Fin.val_pred, ite_eq_right (not_le_of_gt (show i.val < j.val from h))]
  · rename_i h
    rw [Fin.coe_castPred, ite_eq_left (not_lt.mp (show ¬ i.val < j.val from h))]

private theorem old_jump (b : Bool) (i : Fin n) (z : Position n) (j : Fin (n+1))
    (hj : j ≠ i.succ) :
    jump j (insertComplex b i z 0) = jump (i.predAbove j) z := by
  have hne : j.val ≠ i.val + 1 := fun h => hj (Fin.ext h)
  have hz : (i.predAbove j).val = 0 ↔ j.val = 0 := by
    rw [predAbove_val]
    split <;> omega
  by_cases h : j.val = 0
  · simp only [jump, dite_eq_left h, dite_eq_left (hz.mpr h), insertComplex_zero]
  · have hp : i.predAbove ⟨j.val - 1, by omega⟩ =
        ⟨(i.predAbove j).val - 1, by omega⟩ := by
      apply Fin.ext
      simp only [predAbove_val]
      split_ifs <;> omega
    simp only [jump, dite_eq_right h, dite_eq_right (mt hz.mp h), insertComplex_zero, hp]

private theorem new_jump (b : Bool) (i : Fin n) (z : Position n) (u : Fin 3 → ℂ) :
    jump i.succ (insertComplex b i z u) = side b • (fun k => (u k).im) := by
  have hp : (⟨i.succ.val - 1, by omega⟩ : Fin (n+1)) = i.castSucc := Fin.ext (by simp)
  have h : insertComplex b i z u ((slot b i).succAbove i) = z i :=
    Fin.insertNth_apply_succAbove _ _ _ _
  have h' : insertComplex b i z u (slot b i) = z i + u := Fin.insertNth_apply_same _ _ _
  rw [jump, dite_eq_right (show i.succ.val ≠ 0 by simp), hp]
  funext k
  cases b <;> simp [slot] at h h' <;> simp [h, h', side]

/-- For simultaneous small perturbations of the base word and the relative variable,
only the imaginary direction of the new gap needs to be checked. -/
theorem insertComplex_mem (b : Bool) (i : Fin n) {z : Position n} (hz : z ∈ forwardTube 2 n) :
    ∀ᶠ q : Position n × (Fin 3 → ℂ) in 𝓝 (z, 0), q.2 ∈ SCV.TubeDomain (edgeCone b) →
      insertComplex b i q.1 q.2 ∈ forwardTube 2 (n+1) := by
  have ha : ∀ᶠ q : Position n × (Fin 3 → ℂ) in 𝓝 (z, 0), ∀ j : Fin (n+1), j ≠ i.succ →
      InOpenForwardCone 2 (jump j (insertComplex b i q.1 q.2)) := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j = i.succ
    · exact Eventually.of_forall fun _ h => (h hj).elim
    have h : InOpenForwardCone 2 (jump j (insertComplex b i z 0)) := by
      rw [old_jump b i z j hj]
      exact (tube_iff_jump z).mp hz _
    have he : ∀ᶠ q : Position n × (Fin 3 → ℂ) in 𝓝 (z, 0),
        InOpenForwardCone 2 (jump j (insertComplex b i q.1 q.2)) :=
      ((isOpen_inOpenForwardCone 2).preimage
        ((jump_cont j).comp (insertComplex_diff b i).continuous)).mem_nhds h
    exact he.mono fun _ h _ => h
  filter_upwards [ha] with q hq hu
  rw [tube_iff_jump]
  intro j
  by_cases hj : j = i.succ
  · subst j
    rw [new_jump, ← IsingI.openFutureCone_iff]
    exact hu
  · exact hq j hj

#check @open_edgeCone
#print axioms open_edgeCone
#check @cone_edgeCone
#print axioms cone_edgeCone
#check @insertComplex_diff
#print axioms insertComplex_diff
#check @insertComplex_add_real_iff
#print axioms insertComplex_add_real_iff
#check @insertComplex_mem
#print axioms insertComplex_mem

end StressTensor.IsingIII.OPE.Buffered.Tube
