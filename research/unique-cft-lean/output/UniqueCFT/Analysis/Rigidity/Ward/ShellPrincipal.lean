module

public import UniqueCFT.Analysis.Rigidity.Ward.Removable
public import UniqueCFT.Analysis.Rigidity.Ward.Channel
public import UniqueCFT.Analysis.Rigidity.Ward.ShellExpansion

/-! Project a shrinking shell integral onto its energy-three part.
For the quadratic velocity term there is one extra power of radius,
so that only energy two could remain. Its test is odd. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile (Vector)
open MeasureTheory Filter Set Finset

variable {α X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Set X} {r : ℝ} {u : X → ℕ → V}

theorem Small.weight (hu : Small S r u) (hr : r ∈ Set.Ico 0 1) :
    Small S r (fun x n => r^n • u x n) := by
  obtain ⟨C,hC,h⟩ := hu
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn x hx
  rw [norm_smul_of_nonneg (pow_nonneg hr.1 n)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr.1 hr.2.le)).trans (hn x hx)

theorem Removable.vanish (h : ∀ x ∈ S, u x = 0) : Removable S r u := by
  refine Small.removable ⟨0,le_rfl,?_⟩
  exact Eventually.of_forall fun _ x hx => by simp [h x hx]

theorem Removable.congr (hu : Removable S r u) {v : X → ℕ → V} (hr : 0 ≤ r)
    (h : ∀ x ∈ S, u x = v x) : Removable S r v := by
  have he : Removable S r (v-u) := Removable.vanish (fun x hx => by simp [h x hx])
  simpa only [sub_add_cancel] using he.add hu hr

variable [Fintype α] {W : α → Type*}
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    [∀ i, CompleteSpace (W i)] [CompleteSpace V]
    {G : ∀ i, Vector → W i} {a : α}
    {w : Vector → ℝ} {f : X → Vector → V} {T : ∀ i, X → W i →L[ℝ] V}

def shell (w : Vector → ℝ) (r : ℝ) (f : X → Vector → V) (x : X) (n : ℕ) : V :=
  (r^n)^3 • ∫ z, w z • f x (r^n • z)

def part (T : ∀ i, X → W i →L[ℝ] V) (G : ∀ i, Vector → W i) (i : α) (x : X) (z : Vector) :=
  T i x (G i z)

theorem Channels.shell_main (h : Channels a G) (hw : ShellTest w)
    (hg : ∀ i, ContinuousOn (G i) {z | z ≠ 0})
    (hs : Small S h.r (shell w h.r f - ∑ i, shell w h.r (part T G i))) :
    Removable S h.r (shell w h.r f - shell w h.r (part T G a)) := by
  classical
  have hu : Removable S h.r (∑ i ∈ univ.erase a, shell w h.r (part T G i)) := by
    refine Removable.sum h.ratio.1.le (fun i hi => Removable.channel
      (mt (h.critical i).mp (mem_erase.mp hi).1) (m := h.m i) ?_)
    exact fun x _ => hw.order h.ratio.1.ne' (h.order i) (h.scale i) (hg i) (T i x) 3
  have he := hs.removable.add hu h.ratio.1.le
  rwa [← add_sum_erase _ _ (mem_univ a),← sub_sub,sub_add_cancel] at he

theorem Channels.shell_quadratic (h : Channels a G) (hw : ShellTest w)
    (hg : ∀ i, ContinuousOn (G i) {z | z ≠ 0})
    (hs : Small S h.r (shell w h.r f - ∑ i, shell w h.r (part T G i)))
    (hz : ∀ i, h.r*(h.r^3*h.q i) = 1 → ∀ x ∈ S, shell w h.r (part T G i) x = 0) :
    Removable S h.r (fun x n => h.r^n • shell w h.r f x n) := by
  let U i (x : X) (n : ℕ) := h.r^n • shell w h.r (part T G i) x n
  have hu : Removable S h.r (∑ i, U i) := by
    apply Removable.sum h.ratio.1.le
    intro i _
    by_cases hi : h.r*(h.r^3*h.q i) = 1
    · exact Removable.vanish fun x hx => by ext n; simp [U,hz i hi x hx]
    exact Removable.channel (m := h.m i) hi fun x _ =>
      (hw.order h.ratio.1.ne' (h.order i) (h.scale i) (hg i) (T i x) 3).weight h.r
  refine (((hs.weight ⟨h.ratio.1.le,h.ratio.2⟩).removable.add hu h.ratio.1.le).congr
    h.ratio.1.le fun x _ => ?_)
  ext n
  simp only [Pi.add_apply,Pi.sub_apply,Finset.sum_apply,smul_sub,Finset.smul_sum,U,sub_add_cancel]

end UniqueCFT.Rigidity.Ward
end
