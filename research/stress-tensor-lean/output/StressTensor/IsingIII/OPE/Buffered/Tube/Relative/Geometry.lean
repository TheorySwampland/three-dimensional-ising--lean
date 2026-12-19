module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Point

/-! Adjacent insertion into the absolute forward tube. Only the new
edge collapses at zero separation. All the old edges stay in the open
cone under a sufficiently small perturbation of the time coordinate. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open Filter QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.Foundation.Tube
open QFTInfra.WightmanAxiom
open scoped Topology

variable {n : ℕ}

/-- The later slot has positive imaginary time displacement. -/
def side (b : Bool) : ℝ := if b then 1 else -1

/-- A real displacement with an imaginary time regulator. -/
def offset (b : Bool) (ε : ℝ) (w : Point 2) : Fin 3 → ℂ :=
  fun k => (w k : ℂ) + (side b : ℂ) * (ε : ℂ) * Complex.I * (if k = 0 then 1 else 0)

private def edge (y : Config 2 n) (j : Fin n) : Point 2 :=
  if h : j.val = 0 then y j else y j - y ⟨j.val - 1, by omega⟩

private theorem edges (y : Config 2 n) :
    y ∈ ForwardConeAbs 2 n ↔ ∀ j, InOpenForwardCone 2 (edge y j) := by
  simp only [ForwardConeAbs, Set.mem_ofPred_eq]
  apply forall_congr'
  intro j
  by_cases hj : j.val = 0
  · simp [edge, hj]
  · simp only [edge, dite_eq_right hj]; rfl

/-- Identify the two adjacent slots with the original slot. -/
private def foldIndex (i : Fin n) (j : Fin (n+1)) : Fin n :=
  ⟨if j.val ≤ i.val then j.val else j.val - 1, by split <;> omega⟩

private theorem fold_val (i : Fin n) (j : Fin (n+1)) :
    (foldIndex i j).val = if j.val ≤ i.val then j.val else j.val - 1 := rfl

private def shifted (b : Bool) (i : Fin n) (y : Config 2 n) (ε : ℝ) : Config 2 (n+1) :=
  fun j k => y (foldIndex i j) k +
    if j = (if b then i.succ else i.castSucc) ∧ k = 0 then side b * ε else 0

private theorem insert_im (b : Bool) (i : Fin n) (z : Position n) (ε : ℝ) (w : Point 2) :
    (fun j k => (((if b then i.succ else i.castSucc).insertNth (z i + offset b ε w) z :
      Position (n+1)) j k).im) = shifted b i (fun j k => (z j k).im) ε := by
  funext j k
  rcases Fin.eq_self_or_eq_succAbove (if b then i.succ else i.castSucc) j with rfl | ⟨l, rfl⟩
  · have h : foldIndex i (if b then i.succ else i.castSucc) = i := by
      cases b <;> exact Fin.ext (by simp [fold_val])
    by_cases hk : k = 0 <;> simp [shifted, h, offset, hk]
  · have h : foldIndex i ((if b then i.succ else i.castSucc).succAbove l) = l := by
      apply Fin.ext
      rw [fold_val, Fin.succAbove]
      split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
    simp [shifted, h, Fin.succAbove_ne]

private theorem edge_cont (b : Bool) (i : Fin n) (y : Config 2 n) (j : Fin (n+1)) :
    Continuous (fun ε => edge (shifted b i y ε) j) := by
  have hc (l : Fin (n+1)) : Continuous (fun ε => shifted b i y ε l) := by
    apply continuous_pi
    intro k
    by_cases h : l = (if b then i.succ else i.castSucc) ∧ k = 0
    · simp only [shifted, ite_eq_left h]
      fun_prop
    · simp only [shifted, ite_eq_right h]
      exact continuous_const
  by_cases hj : j.val = 0
  · simp only [edge, dite_eq_left hj]
    exact hc j
  · simp only [edge, dite_eq_right hj]
    exact (hc j).sub (hc _)

private theorem old_edge (b : Bool) (i : Fin n) (y : Config 2 n)
    (j : Fin (n+1)) (hj : j ≠ i.succ) :
    edge (shifted b i y 0) j = edge y (foldIndex i j) := by
  have h0 (k : Fin (n+1)) : shifted b i y 0 k = y (foldIndex i k) := by
    funext l
    simp [shifted]
  have hne : j.val ≠ i.val + 1 := fun h => hj (Fin.ext h)
  have hz : (foldIndex i j).val = 0 ↔ j.val = 0 := by
    rw [fold_val]
    split <;> omega
  by_cases h : j.val = 0
  · rw [edge, edge, dite_eq_left h, dite_eq_left (hz.mpr h), h0]
  · have hp : foldIndex i ⟨j.val - 1, by omega⟩ =
        ⟨(foldIndex i j).val - 1, by omega⟩ := by
      apply Fin.ext
      simp only [fold_val]
      split_ifs <;> omega
    rw [edge, edge, dite_eq_right h, dite_eq_right (mt hz.mp h), h0, h0, hp]

private theorem new_edge (b : Bool) (i : Fin n) (y : Config 2 n) {ε : ℝ} (hε : 0 < ε) :
    InOpenForwardCone 2 (edge (shifted b i y ε) i.succ) := by
  have hp : (⟨i.succ.val - 1, by omega⟩ : Fin (n+1)) = i.castSucc := Fin.ext (by simp)
  have hs : foldIndex i i.succ = i := Fin.ext (by simp [fold_val])
  have hc : foldIndex i i.castSucc = i := Fin.ext (by simp [fold_val])
  have hn : i.castSucc ≠ i.succ := i.castSucc_lt_succ.ne
  have he : edge (shifted b i y ε) i.succ = fun k => if k = 0 then ε else 0 := by
    rw [edge, dite_eq_right (show i.succ.val ≠ 0 by simp), hp]
    funext k
    cases b <;> by_cases hk : k = 0 <;>
      simp [shifted, side, hs, hc, hn, hn.symm, hk]
  rw [he, ← IsingI.openFutureCone_iff]
  refine ⟨by simpa using hε, ?_⟩
  simp [square, metric, dotProduct, Matrix.mulVec_diagonal]
  exact hε.ne'

/-- Insert next to slot `i` on either side. The time regulator is uniform
in the real displacement, including when the first slot is split. -/
theorem exists_insert (b : Bool) (i : Fin n) {z : Position n} (hz : z ∈ forwardTube 2 n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε ≤ δ → ∀ w : Point 2,
      (if b then i.succ else i.castSucc).insertNth (z i + offset b ε w) z ∈
        forwardTube 2 (n+1) := by
  rw [IsingI.forwardTube_eq, forwardTube_eq_imPreimage, Set.mem_ofPred_eq, edges] at hz
  let y : Config 2 n := fun j k => (z j k).im
  have ha : ∀ᶠ ε : ℝ in 𝓝 0, ∀ j : Fin (n+1), j ≠ i.succ →
      InOpenForwardCone 2 (edge (shifted b i y ε) j) := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j = i.succ
    · exact Eventually.of_forall fun _ h => (h hj).elim
    have h : InOpenForwardCone 2 (edge (shifted b i y 0) j) := by
      rw [old_edge b i y j hj]
      exact hz _
    have he : ∀ᶠ ε : ℝ in 𝓝 0, InOpenForwardCone 2 (edge (shifted b i y ε) j) :=
      ((isOpen_inOpenForwardCone 2).preimage (edge_cont b i y j)).mem_nhds h
    exact he.mono fun _ h _ => h
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp ha
  refine ⟨δ / 2, half_pos hδ, fun ε hε hεδ w => ?_⟩
  have hm : ε ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε]
    exact hεδ.trans_lt (half_lt_self hδ)
  rw [IsingI.forwardTube_eq, forwardTube_eq_imPreimage, Set.mem_ofPred_eq, insert_im, edges]
  intro j
  by_cases hj : j = i.succ
  · subst j
    exact new_edge b i y hε
  · exact hball hm j hj

#check @exists_insert
#print axioms exists_insert

end StressTensor.IsingIII.OPE.Buffered.Tube
