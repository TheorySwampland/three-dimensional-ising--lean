module

public import UniqueCFT.Lattice.Report.Collar.Face

/-! Ordered growth of a lattice cube. A face has the full width of the
current box, so no separate cost is incurred at edges or corners. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit


def stageLow (r h i : ℕ) : Site :=
  fun j => if 3 + j.val < i then -(r : ℤ) - h else -(r : ℤ)

def stageHigh (r h i : ℕ) : Site :=
  fun j => if j.val < i then (r : ℤ) + h else (r : ℤ)

/-- The six steps extend first the three upper faces and then the lower ones. -/
def stage (r h i : ℕ) : Finset Site := rect (stageLow r h i) (stageHigh r h i)

lemma stage_zero (r h : ℕ) : stage r h 0 = box r := by
  ext x
  simp [stage, mem_rect, stageLow, stageHigh, box]

lemma stage_six (r h : ℕ) : stage r h 6 = box (r+h) := by
  ext x
  simp only [stage, mem_rect, stageLow, stageHigh, box, Fintype.mem_piFinset, Finset.mem_Icc]
  apply forall_congr'
  intro j
  have hj := j.isLt
  split_ifs <;> omega

lemma stage_between (r h i : ℕ) :
    box r ⊆ stage r h i ∧ stage r h i ⊆ box (r+h) := by
  constructor <;> intro x hx
  · simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hx
    apply mem_rect.mpr
    intro j
    have := hx j
    simp only [stageLow, stageHigh]
    split_ifs <;> omega
  · have ht := mem_rect.mp hx
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
    intro j
    have he := ht j
    simp only [stageLow, stageHigh] at he
    split_ifs at he <;> omega

theorem stage_face {r R h i : ℕ} (hs : h ≤ R) (hw : 5 * R ≤ 2 * r) (hi : i < 6) :
    ∃ d : Site, latticeRadius d ≤ h ∧ Face (stage r h i) (stage r h (i+1)) d R := by
  have hwidth (j : Fin 3) : stageLow r h i j + 5 * (R : ℤ) ≤ stageHigh r h i j := by
    simp only [stageLow, stageHigh]
    split_ifs <;> omega
  by_cases ht : i < 3
  · let j : Fin 3 := ⟨i, ht⟩
    have hl : stageLow r h (i+1) = stageLow r h i := by
      funext z
      simp only [stageLow]
      split_ifs <;> omega
    have hu : stageHigh r h (i+1) = stageHigh r h i + step j h := by
      funext z
      simp only [stageHigh, step, Pi.add_apply, Fin.ext_iff]
      have hj : j.val = i := rfl
      split_ifs <;> omega
    refine ⟨step j h, step_radius _ _, ?_⟩
    rw [stage, stage, hl, hu]
    exact face_right _ _ _ hs (hwidth j)
  · let j : Fin 3 := ⟨i-3, by omega⟩
    have hu : stageHigh r h (i+1) = stageHigh r h i := by
      funext z
      have hz := z.isLt
      simp only [stageHigh]
      split_ifs <;> omega
    have hl : stageLow r h (i+1) = stageLow r h i - step j h := by
      funext z
      simp only [stageLow, step, Pi.sub_apply, Fin.ext_iff]
      have hj : j.val = i - 3 := rfl
      split_ifs <;> omega
    refine ⟨-step j h, (neg_radius _).trans_le (step_radius _ _), ?_⟩
    rw [stage, stage, hl, hu]
    exact face_left _ _ _ hs (hwidth j)

theorem face_layer_subset {r h i : ℕ} :
    stage r h (i+1) \ stage r h i ⊆ box (r+h) \ box r := by
  intro x hx
  obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hx
  exact Finset.mem_sdiff.mpr
    ⟨(stage_between r h (i+1)).2 h₁, fun hr => h₂ ((stage_between r h i).1 hr)⟩

variable (ν : ProbabilityMeasure SpinConfiguration) {I J K W : Finset Site}

private lemma three_layers (hi : I ⊆ J) (hj : J ⊆ K) :
    K \ I = (J \ I) ∪ (K \ J) := by
  ext x
  have h₁ : x ∈ I → x ∈ J := fun hx => hi hx
  have h₂ : x ∈ J → x ∈ K := fun hx => hj hx
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

lemma loss_inside (B : Finset Site) (hi : I ⊆ J) (hj : J ⊆ K) :
    loss ν (K \ I) I B ≤ loss ν (J \ I) I B + loss ν (K \ J) J B := by
  have hu : I ∪ (J \ I) = J := by
    ext x
    simp
    exact fun hx => hi hx
  rw [three_layers hi hj]
  simpa only [hu] using loss_union ν I (J \ I) (K \ J) B

lemma loss_outside (B : Finset Site) (hi : I ⊆ J) (hj : J ⊆ K) (hk : K ⊆ W) :
    loss ν (K \ I) (W \ K) B ≤ loss ν (J \ I) (W \ J) B + loss ν (K \ J) (W \ K) B := by
  have hu : (W \ K) ∪ (K \ J) = W \ J := by
    ext x
    have h₁ : x ∈ J → x ∈ K := fun hx => hj hx
    have h₂ : x ∈ K → x ∈ W := fun hx => hk hx
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [three_layers hi hj, Finset.union_comm, add_comm]
  simpa only [hu] using loss_union ν (W \ K) (K \ J) (J \ I) B

end UniqueCFT.Report.Collar
end
