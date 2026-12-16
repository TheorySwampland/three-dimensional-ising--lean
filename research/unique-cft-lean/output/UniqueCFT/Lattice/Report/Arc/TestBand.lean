module

public import UniqueCFT.Lattice.Report.Arc.TaperBound
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel

/-! Discrete summation by parts on the fine lattice and on a coarse
cell. Pairing opposite offsets removes the first-order term from the
even part of the response. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Rigidity.Profile Filter
open scoped Topology

variable {E : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ}

theorem weigh_left_add (w v : Site →₀ ℝ) (f : Site → E) :
    weigh (w+v) f = weigh w f + weigh v f :=
  (Finsupp.linearCombination ℝ f).map_add w v

theorem weigh_left_sub (w v : Site →₀ ℝ) (f : Site → E) :
    weigh (w-v) f = weigh w f - weigh v f :=
  (Finsupp.linearCombination ℝ f).map_sub w v

variable (hn : 2 ≤ n)

theorem weigh_shift (j : ℕ) (s : Site) (f : Site → E) :
    weigh (taper hn j 0) (fun z => f (z+s)) = weigh (taper hn j (-realPoint s)) f := by
  have h (z : Site) : taper hn j (-realPoint s) (z+s) = taper hn j 0 z := by
    rw [← real_neg,taper_shift,add_neg_cancel_right]
  unfold weigh
  refine Finset.sum_bij (fun z _ => z+s) ?_ ?_ ?_ ?_
  · intro z hz
    rw [Finsupp.mem_support_iff,h]
    exact Finsupp.mem_support_iff.mp hz
  · exact fun _ _ _ _ he => add_right_cancel he
  · intro z hz
    refine ⟨z-s,?_,sub_add_cancel z s⟩
    rw [Finsupp.mem_support_iff,← h,sub_add_cancel]
    exact Finsupp.mem_support_iff.mp hz
  · intro z _
    rw [h]

theorem test_first (u : Position) {f : Site → ℝ} (hf : BandDecay n 2 f) :
    Tendsto (fun j => weigh (taper hn j u) f - weigh (taper hn j 0) f) atTop (𝓝 0) := by
  simpa only [weigh_left_sub] using (taper_first hn u).test hn (by decide) hf

theorem test_second (u : Position) {f : Site → ℝ} (hf : BandDecay n 1 f) :
    Tendsto (fun j => weigh (taper hn j u) f + weigh (taper hn j (-u)) f -
      (weigh (taper hn j 0) f + weigh (taper hn j 0) f)) atTop (𝓝 0) := by
  simpa only [weigh_left_sub,weigh_left_add] using (taper_second hn u).test hn (by decide) hf

theorem test_pair (u : Position) {f g : Site → ℝ}
    (hfg : BandDecay n 2 (fun z => f z - g z)) (hg : BandDecay n 1 g) :
    Tendsto (fun j =>
      (weigh (taper hn j 0) f - weigh (taper hn j u) f) +
      (weigh (taper hn j 0) g - weigh (taper hn j (-u)) g)) atTop (𝓝 0) := by
  have h := (test_first hn u hfg).neg.sub (test_second hn u hg)
  rw [neg_zero,sub_zero] at h
  refine h.congr (fun j => ?_)
  rw [weigh_sub,weigh_sub]
  abel

theorem test_cell (f : Site → Site → ℝ)
    (hs : ∀ s ∈ Seam.cell n 0, BandDecay n 2 (fun z => f s z - f (-s) z) ∧ BandDecay n 1 (f (-s)))
    (he : ∀ g : Site → ℝ, (∑ s ∈ Seam.cell n 0, g (-s)) = ∑ s ∈ Seam.cell n 0, g s) :
    Tendsto (fun j => ∑ s ∈ Seam.cell n 0,
      (weigh (taper hn j 0) (f s) -
        weigh (cellWeight (show 0 < n by omega) (taper hn (j+1) 0) s) (f s))) atTop (𝓝 0) := by
  let G (j : ℕ) (s : Site) := weigh (taper hn j 0) (f s) -
    weigh (taper hn j ((n:ℝ)⁻¹ • realPoint s)) (f s)
  have hh (s : Site) (h : s ∈ Seam.cell n 0) :
      Tendsto (fun j => G j s + G j (-s)) atTop (𝓝 0) := by
    unfold G
    simp only [real_neg,smul_neg]
    exact test_pair hn _ (hs s h).1 (hs s h).2
  have ht := (tendsto_finsetSum (Seam.cell n 0) hh).div_const 2
  simp only [Finset.sum_const_zero,zero_div] at ht
  refine ht.congr (fun j => ?_)
  rw [Finset.sum_add_distrib,he (G j),add_self_div_two]
  simp only [G,taper_cell]

end UniqueCFT.Report.Arc
end
