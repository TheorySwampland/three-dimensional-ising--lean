module

public import UniqueCFT.Analysis.Rigidity.Ward.SlotGrowth
public import UniqueCFT.Analysis.Rigidity.Profile.FixedSlot

/-! Pass one growing leg to the limiting many-point kernel.
For every nonresonant output the discrete recurrence then removes
the whole interior contribution, without a separate large-energy
threshold. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile Filter Real
open scoped Topology

variable {ι V E F W : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {b : ℕ} {δ : Gap ι} {A : V ≃L[ℝ] V} {f : Grid ι → V}
    {x : Point ι} {y : ℕ → Grid ι}

theorem slot_error (h : Scheme b δ A f) (hx : x ∈ δ.region)
    (hy : ∀ᶠ n in atTop, site b n (y n) = x) (P : V →L[ℝ] F →L[ℝ] W)
    (C : F →L[ℝ] F) (T : E →L[ℝ] E) (J : ℕ → E →L[ℝ] F) (v : E)
    (hJ : ∃ s : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ r, ‖J r‖ ≤ K * ((b:ℝ)^r)^s)
    (d i j : ℕ) :
    Tendsto (fun k =>
      let n := k+i+j
      let r := k/(d+1)+i
      P (normalized A f n (y n)) (legValue C T J v n r) -
        P (kernel b A f x) (legValue C T J v n r)) atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ => k+i+j) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ k+i+j by omega) tendsto_id
  exact h.growing_slot hx hy P ht _ (leg_offset C T J v d i j h.base hJ)

theorem slot_discard (h : Scheme b δ A f) (hx : x ∈ δ.region)
    (hy : ∀ᶠ n in atTop, site b n (y n) = x) (P : V →L[ℝ] F →L[ℝ] W)
    (C : F →L[ℝ] F) (T : E →L[ℝ] E) (J : ℕ → E →L[ℝ] F) (v : E)
    (hJ : ∃ s : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ r, ‖J r‖ ≤ K * ((b:ℝ)^r)^s)
    {e : ℝ} {m n : ℕ} (he : e ≠ 3)
    (hC : (C-exp (-e*log b) • 1)^m = 0) (hT : (T-exp (3*log b) • 1)^n = 0) (d : ℕ) :
    Discard (fun k i j => P (normalized A f (k+i+j) (y (k+i+j)))
      (legValue C T J v (k+i+j) (k/(d+1)+i))) :=
  (leg_discard C T J v h.base he hC hT (P (kernel b A f x)) d).approx
    (slot_error h hx hy P C T J v hJ d)

theorem Discard.extract {S : Finset ℝ} (hs : 3 ∈ S)
    {u v : Offset W} {g : ℝ → Offset W}
    (ht : ∀ i j, Tendsto (fun k => u k i j - ∑ e ∈ S, g e k i j) atTop (𝓝 0))
    (hne : ∀ e ∈ S, e ≠ 3 → Discard (g e))
    (hc : Discard (g 3 - v)) : Discard (u - v) := by
  classical
  have hw : Discard (∑ e ∈ S.erase 3, g e) := Discard.sum fun e he =>
    hne e (Finset.mem_of_mem_erase he) (Finset.ne_of_mem_erase he)
  refine (hw.add hc).approx fun i j => (ht i j).congr fun k => ?_
  rw [← Finset.sum_erase_add _ _ hs]
  simp only [Pi.sub_apply,Pi.add_apply,Finset.sum_apply,← add_sub_assoc,
    sub_sub_sub_cancel_right]

end UniqueCFT.Rigidity.Ward
end
