module

public import UniqueCFT.Entropy.Inner.Far.Pass
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.Linarith

/-! The central sweep map is injective. Simultaneous arrivals among
the selected roots have zero lattice measure at every fixed radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column

open Set Real Metric MeasureTheory

variable {g : Column} {r : ℝ}

theorem measurable_sweepBand (g : Column) : MeasurableSet g.sweepBand :=
  measurableSet_Ioo.prod measurableSet_Ioc

namespace Valid

variable (h : g.Valid)
include h

theorem pass_injOn (hr : 0 < r) : InjOn (pass r) g.sweepBand := by
  rintro ⟨p,θ⟩ ⟨_,hθ⟩ ⟨u,φ⟩ ⟨_,hφ⟩ he
  have hc := congrArg (clock r) he
  rw [clock_pass hr (h.section_quarter hθ),clock_pass hr (h.section_quarter hφ)] at hc
  have hx := congrArg Complex.re he
  simp only [pass,neg_inj,mul_right_inj' hr.ne'] at hx
  have ha := h.section_quarter hθ
  have hb := h.section_quarter hφ
  refine Prod.ext hc (strictMonoOn_sin.injOn ?_ ?_ hx)
  · exact ⟨by linarith only [ha.1,pi_pos],ha.2⟩
  exact ⟨by linarith only [hb.1,pi_pos],hb.2⟩

theorem track_subset (hr : r ∈ Icc g.N (2*g.N)) : g.track r ⊆ g.U r := by
  rintro _ ⟨⟨p,θ⟩,⟨hp,hθ⟩,rfl⟩
  exact h.pass_inside hr hp hθ

theorem window_track (hr : r ∈ Icc g.N (2*g.N)) : Window (g.track r) :=
  ⟨g.measurable_sweepBand.image_of_continuousOn_injOn
    (pass_continuous r).continuousOn (h.pass_injOn (h.scale.trans_le hr.1)),
    (g.window_U _).bounded.subset (h.track_subset hr)⟩

theorem track_entry (hr : r ∈ Icc g.N (2*g.N)) {z : ℂ} (hz : z ∈ g.track r) :
    clock r z ∈ Ioo 0 g.ρ ∧ ‖z - up (clock r z - r)‖ = r ∧
      ∀ p, p ≤ g.ρ → (z ∈ g.top r p ↔ clock r z < p) := by
  obtain ⟨⟨t,θ⟩,⟨ht,hθ⟩,rfl⟩ := hz
  have hp := h.scale.trans_le hr.1
  rw [clock_pass hp (h.section_quarter hθ)]
  exact ⟨ht,pass_radius hp t θ,fun _ he => h.pass_top hr hθ he⟩

theorem ae_track (hr : r ∈ Icc g.N (2*g.N)) :
    ∀ᵐ ω ∂law, InjOn (fun i => clock r (position ω i)) (sites ω (g.track r)) := by
  let E := {p : ℂ × ℂ | ‖p.2 - up (clock r p.1 - r)‖ = r}
  have hc : Continuous up :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hm : MeasurableSet E := measurableSet_eq_fun
    (measurable_snd.sub (hc.measurable.comp (((clock_continuous r).measurable.comp
      measurable_fst).sub_const _))).norm measurable_const
  have hf (x : ℂ) (hx : x ∈ g.track r) (w : ℂ) (hw : w ≠ 0) :
      {a : Circle | (x,rotation a w + x) ∈ E}.Finite := by
    have hu := (h.track_entry hr hx).2.1
    have hn := norm_pos_iff.mp ((h.scale.trans_le hr.1).trans_eq hu.symm)
    refine (finite_shift_circle hw hn r).subset ?_
    intro a ha
    change ‖rotation a w + (x - up (clock r x - r))‖ = r
    rwa [← add_sub_assoc]
  filter_upwards [ae_distinct_pairs (h.window_track hr) hm hf] with ω hω
  intro i hi j hj he
  by_contra hn
  apply hω i hi j (Ne.symm hn)
  change ‖position ω j - up (clock r (position ω i) - r)‖ = r
  dsimp only at he
  rw [he]
  exact (h.track_entry hr ((mem_sites (h.window_track hr).bounded).mp hj)).2.1

end Valid
end UniqueCFT.Entropy.Sweep.Inner.Far.Column
end
