module

public import StressTensor.IsingIII.RealTime.Tube.Regular
public import UniqueCFT.Conformal.Tube.Ordered

/-! Absolute forward-tube coordinates and individual complex displacements.
The first incoming increment is measured from the origin. For a word
with a displacement to the right of each letter the last slot may be
filled independently, since it acts only on the vacuum. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Tube

open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain Filter Set
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open scoped InnerProductSpace Topology

variable (R : WightmanFamily 2) {z w : PointC} {a b : Point 2} {t : ℝ} {u : ℂ}

open QFTInfra.Foundation.Tube (forwardTube)
variable {n : ℕ} {v : ComplexConfig 2 n} {i j : Fin n}

/-- Incoming displacements, with the convention of the absolute forward tube. -/
def increment (v : ComplexConfig 2 n) (i : Fin n) : PointC :=
  v i - if i.val = 0 then 0 else v ⟨i.val-1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

theorem increment_zero (v : ComplexConfig 2 (n+1)) : increment v 0 = v 0 := by
  simp [increment]

theorem increment_succ (v : ComplexConfig 2 (n+1)) (i : Fin n) :
    increment v i.succ = v i.succ - v i.castSucc := by
  simp [increment]
  rfl

theorem increment_region (hv : v ∈ forwardTube 2 n) (i : Fin n) :
    increment v i ∈ region := by
  have hi := hv i
  by_cases he : i.val = 0
  · simp only [increment, he, ↓reduceIte, sub_zero]
    simp only [he, ↓reduceIte, sub_zero] at hi
    exact hi
  simp only [increment, he, ↓reduceIte]
  simp only [he, ↓reduceIte] at hi
  exact hi

theorem succ_region {v : ComplexConfig 2 (n+1)} (hv : v ∈ forwardTube 2 (n+1))
    (i : Fin n) : v i.succ - v i.castSucc ∈ region := by
  rw [← increment_succ]
  exact increment_region hv _

theorem point_region (hv : v ∈ forwardTube 2 n) (i : Fin n) : v i ∈ region := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero =>
      rw [← increment_zero v]
      exact increment_region hv _
    | succ i ih =>
      have h := region_add (succ_region hv i) (region_closed ih)
      rwa [sub_add_cancel] at h

theorem sub_region (hv : v ∈ forwardTube 2 n) (hij : i < j) : v j - v i ∈ region := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction j using Fin.induction with
    | zero => exact (not_lt_of_ge (Fin.zero_le _) hij).elim
    | succ j ih =>
      have hle : i ≤ j.castSucc := Nat.lt_succ_iff.mp hij
      rcases hle.eq_or_lt with he | hlt
      · rw [he]
        exact succ_region hv _
      have h := region_add (succ_region hv j) (region_closed (ih hlt))
      rwa [sub_add_sub_cancel] at h

theorem differentiable_increment (n : ℕ) :
    Differentiable ℂ (increment (n := n)) := by
  apply differentiable_pi.mpr
  intro i
  by_cases hi : i.val = 0
  · simp only [increment, hi, ↓reduceIte, sub_zero]
    exact _root_.differentiable_apply i
  simp only [increment, hi, ↓reduceIte]
  exact (_root_.differentiable_apply i).sub (_root_.differentiable_apply _)

/-- Outgoing displacements between consecutive letters, with a prescribed final value. -/
def after (q : PointC) (v : ComplexConfig 2 n) (i : Fin n) : PointC :=
  if hi : i.val+1 < n then v ⟨i.val+1,hi⟩ - v i else q

theorem after_castSucc (q : PointC) (v : ComplexConfig 2 (n+1)) (i : Fin n) :
    after q v i.castSucc = v i.succ - v i.castSucc := by
  rw [after, dite_eq_left (show i.castSucc.val + 1 < n+1 from Nat.succ_lt_succ i.isLt)]
  rfl

theorem after_last (q : PointC) (v : ComplexConfig 2 (n+1)) :
    after q v (Fin.last n) = q := by
  simp [after]

theorem after_region {q : PointC} (hq : q ∈ region) (hv : v ∈ forwardTube 2 n) (i : Fin n) :
    after q v i ∈ region := by
  unfold after
  split
  · exact sub_region hv (show i < ⟨i.val+1, _⟩ from Nat.lt_succ_self _)
  · exact hq

theorem differentiable_after (q : PointC) :
    Differentiable ℂ (after (n := n) q) := by
  apply differentiable_pi.mpr
  intro i
  by_cases hi : i.val+1 < n
  · simp only [after, hi, ↓reduceDIte]
    exact (_root_.differentiable_apply _).sub (_root_.differentiable_apply _)
  simp only [after, hi, ↓reduceDIte]
  exact differentiable_const _

theorem differentiable_Z_increment (i : Fin n) :
    DifferentiableOn ℂ (fun v => Z R (increment v i)) (forwardTube 2 n) :=
  (differentiable_Z R).comp ((differentiable_pi.mp (differentiable_increment n) i).differentiableOn)
    (fun _ hv => increment_region hv i)

theorem differentiable_Z_sub (hij : i < j) :
    DifferentiableOn ℂ (fun v => Z R (v j - v i)) (forwardTube 2 n) :=
  (differentiable_Z R).comp
    (((_root_.differentiable_apply j).sub (_root_.differentiable_apply i)).differentiableOn)
    (fun _ hv => sub_region hv hij)

theorem differentiable_Z_after {q : PointC} (hq : q ∈ region) (i : Fin n) :
    DifferentiableOn ℂ (fun v => Z R (after q v i)) (forwardTube 2 n) :=
  (differentiable_Z R).comp ((differentiable_pi.mp (differentiable_after q) i).differentiableOn)
    (fun _ hv => after_region hq hv i)

theorem realPoint_sub (a b : Point 2) : realPoint (a-b) = realPoint a - realPoint b := by
  funext k
  simp [realPoint]

theorem after_real (q : PointC) (a : Config 2 n) (i : Fin n) (hi : i.val+1 < n) :
    after q (fun j => realPoint (a j)) i = realPoint (a ⟨i.val+1,hi⟩ - a i) := by
  rw [after, dite_eq_left hi, realPoint_sub]

theorem after_real_closed {q : PointC} (hq : q ∈ closed) (a : Config 2 n) (i : Fin n) :
    after q (fun j => realPoint (a j)) i ∈ closed := by
  by_cases hi : i.val+1 < n
  · rw [after_real q a i hi]
    exact real_closed _
  rw [after, dite_eq_right hi]
  exact hq

theorem tendsto_after {ι : Type*} {l : Filter ι} {F : ι → ComplexConfig 2 n}
    (q : PointC) (hf : Tendsto F l (𝓝 v)) :
    Tendsto (fun j => after q (F j)) l (𝓝 (after q v)) :=
  ((differentiable_after q).continuous.tendsto v).comp hf

end StressTensor.IsingIII.RealTime.Tube
end
