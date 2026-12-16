module

public import UniqueCFT.Lattice.Isolated.Full

/-! A bounded cutoff chosen before the physical mesh. The cutoff may
contain an additional prescribed window. The discarded information is
small after averaging in the shared sampling frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Set Metric Filter MeasureTheory QFTModel.Ising3D UniqueCFT.Isolated

variable {X U : Set ℂ} {N : ℕ → ℝ} {ε : ℝ}

theorem tail_average (ν : CriticalState) (hN : Tendsto N atTop atTop)
    (hp : ∀ n, 0 < N n) (hx : Window X) (hu : Window U) (he : 0 < ε) :
    ∃ L : ℝ, closure X ∪ U ⊆ ball 0 L ∧ ∀ᶠ n in atTop,
      exteriorCost (planeEntropy ν) (magnify (N n) X) (magnify (N n) (ball 0 L)) < ε := by
  have hw : Window (closure X ∪ U) :=
    Window.union ⟨isClosed_closure.measurableSet,hx.bounded.closure⟩ hu
  obtain ⟨d,hd⟩ := exterior_ratio ν (half_pos he)
  obtain ⟨L,hL,ht⟩ := tail_geometry hN hw d
  refine ⟨L,hL,?_⟩
  have hh : closure X ⊆ ball 0 L := subset_union_left.trans hL
  obtain ⟨C,hC⟩ := full_uniform ν hN hx isOpen_ball isBounded_ball hh
  have hm (n) := full_mean ν (hx.magnify (hp n)) ((window_ball 0 L).magnify (hp n))
  suffices ∀ y : ℝ, ε/2 < y → ∀ᵐ ω ∂law, ∀ᶠ n in atTop,
      full ν (magnify (N n) X) (magnify (N n) (ball 0 L)) ω < y by
    have h := StripWindow.average_upper (M := C) (fun n => (hm n).1)
      (hC.mono fun _ hn => ae_of_all _ hn) this (half_lt_self he)
    exact h.mono fun n hn => (hm n).2.symm.trans_lt hn
  intro y hy
  filter_upwards [ht] with ω hω
  filter_upwards [hω] with n hn
  have hs := sites_mono (hw.magnify (hp n)).bounded
    (image_mono (subset_closure.trans (subset_union_left (t := U) (s := closure X)))) ω
  obtain ⟨hi,o,r,hr,hP,hK⟩ := hn
  exact (hd o r hr (hs.trans hi) (fun _ h => hP _ (hs h)) hK).trans_lt hy

end UniqueCFT.Entropy.Sweep.Splice
end
