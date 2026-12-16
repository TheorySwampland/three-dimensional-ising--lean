module

public import UniqueCFT.Analysis.Rigidity.Velocity.ShellLog
public import UniqueCFT.Analysis.Rigidity.Velocity.LogShell
import Mathlib.Tactic.Linarith

/-! Every small subfamily of a cluster admits velocities with one
common reference radius. This includes subfamilies which do not
contain the center of the cluster. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Shell

open Set Real Metric
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {ε R : ℝ} {x : E}

def Calibrated (F : E → ℝ) (m : ℕ) (ε : ℝ) (x : E) : Prop :=
  ∀ p : Fin m → E, (∀ i, ‖p i-x‖ ≤ ‖x‖/2) →
    ∃ U, LogFit F ε (log ‖x‖) p U

theorem Calibrated.on_finset {m : ℕ} (h : Calibrated F m ε x)
    (p : ι → E) (s : Finset ι) (hs : s.card ≤ m)
    (hp : ∀ i ∈ s, ‖p i-x‖ ≤ ‖x‖/2) :
    ∃ U : ι → E, (∀ i ∈ s, Near F ε (p i) (U i)) ∧
      ∀ i ∈ s, ∀ j ∈ s,
        ‖U j-U i-(log ‖p j-p i‖/log ‖x‖) • (p j-p i)‖ ≤ ε*‖p j-p i‖ := by
  obtain ⟨e⟩ : Nonempty (↥s ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hs)
  let y : Fin m → closedBall x (‖x‖/2) :=
    Function.extend e (fun i => ⟨p i.val,mem_closedBall_iff_norm.mpr (hp _ i.property)⟩)
      (fun _ => ⟨x,mem_closedBall_self (div_nonneg (norm_nonneg _) (by norm_num))⟩)
  let q := fun j => (y j).val
  have hq (i : ι) (hi : i ∈ s) : q (e ⟨i,hi⟩) = p i := by
    unfold q y
    rw [e.injective.extend_apply]
  obtain ⟨V,hv⟩ := h q (fun j => mem_closedBall_iff_norm.mp (y j).property)
  refine ⟨fun i => if hi : i ∈ s then V (e ⟨i,hi⟩) else 0,?_,?_⟩
  · intro i hi
    simpa only [dite_eq_left hi,hq i hi] using hv.1 (e ⟨i,hi⟩)
  intro i hi j hj
  simpa only [dite_eq_left hi,dite_eq_left hj,hq i hi,hq j hj] using
    hv.2 (e ⟨i,hi⟩) (e ⟨j,hj⟩)

variable [FiniteDimensional ℝ E]

theorem finite_log [Fintype ι] (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0)
    (hn : ∀ x, 0 ≤ F x) (he : 0 < ε) :
    ∃ R > (0:ℝ), ∀ x : E, x ≠ 0 → ‖x‖ ≤ R →
      ∀ p : ι → E, (∀ i, ‖p i-x‖ ≤ ‖x‖/2) → ∃ U, LogFit F ε (log ‖x‖) p U := by
  obtain ⟨R,hR,hs⟩ := LogBound.shell_log (ι := ι) hF hz hn he
  refine ⟨R/2,half_pos hR,?_⟩
  intro x hx hr p hp
  have ht (i : ι) : ‖p i‖ ≤ R ∧ |log ‖p i‖-log ‖x‖| ≤ 3 := by
    exact ⟨by linarith only [norm_sub_norm_le (p i) x,hp i,hr,hR],close_log hx (hp i)⟩
  obtain ⟨U,hu,hv,hd⟩ := hs ‖x‖ ⟨norm_pos_iff.mpr hx,hr.trans (half_le_self hR.le)⟩ p ht
  exact ⟨U,fun i => ⟨hv i,hu i⟩,hd⟩

theorem calibrated (m : ℕ) (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0)
    (hn : ∀ x, 0 ≤ F x) (he : 0 < ε) :
    ∃ R > (0:ℝ), ∀ x : E, x ≠ 0 → ‖x‖ ≤ R → Calibrated F m ε x :=
  finite_log (ι := Fin m) hF hz hn he

end UniqueCFT.Rigidity.Velocity.Shell
end
