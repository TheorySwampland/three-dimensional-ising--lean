module

public import UniqueCFT.Entropy.Roll.Root
public import UniqueCFT.Entropy.Loop.Placement

/-! Distinct radial arrival times and the averaging of the last
conditional information use the original common lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll.Guard

open UniqueCFT.Entropy.Sweep.Inner Geometry Set Metric MeasureTheory Filter

variable {S : Finset Site → ℝ} {M s r : ℝ} {A B D U V : Set ℂ} {ω : Circle × ℂ} {i : Site}

def time (ω : Circle × ℂ) (i : Site) := ‖position ω i‖

theorem window_annulus (s r : ℝ) : Window (ball (0:ℂ) r \ ball 0 s) :=
  (window_ball _ _).sdiff (window_ball _ _)

theorem history (hi : i ∈ sites ω (ball 0 r \ ball 0 s)) :
    sites ω (ball 0 ‖position ω i‖) = sites ω (ball 0 s) ∪
      earlier (time ω) (sites ω (ball 0 r \ ball 0 s)) i := by
  ext j
  rw [Finset.mem_union, earlier, Finset.mem_filter]
  simp only [time, mem_sites (window_annulus _ _).bounded, mem_sites isBounded_ball, Set.mem_sdiff,
    mem_ball, dist_zero_right, not_lt] at hi ⊢
  constructor
  · intro hj
    exact (lt_or_ge ‖position ω j‖ s).imp_right (fun hh => ⟨⟨hj.trans hi.1,hh⟩,hj⟩)
  exact fun hj => hj.elim (fun h => h.trans_le hi.2) And.right

theorem ae_clock (hs : 0 < s) (r : ℝ) :
    ∀ᵐ ω ∂law, InjOn (time ω) (sites ω (ball 0 r \ ball 0 s)) := by
  let E := {p : ℂ × ℂ | ‖p.2‖ = ‖p.1‖}
  have hm : MeasurableSet E := measurableSet_eq_fun measurable_snd.norm measurable_fst.norm
  have hf (x : ℂ) (hx : x ∈ ball 0 r \ ball 0 s) (w : ℂ) (hw : w ≠ 0) :
      {a : Circle | (x,rotation a w + x) ∈ E}.Finite := by
    have hz : x ≠ 0 := by
      rintro rfl
      exact hx.2 (mem_ball_self hs)
    exact finite_shift_circle hw hz ‖x‖
  filter_upwards [ae_distinct_pairs (window_annulus s r) hm hf] with ω hω
  intro i hi j _ he
  by_contra hn
  exact hω i hi j (Ne.symm hn) he.symm

theorem conditional_mean (S : Finset Site → ℝ) (hu : Window U) (hd : Window D)
    (hv : Window V) :
    Integrable (fun ω => cmi S (sites ω V) (sites ω D) (sites ω U)) law ∧
    (∫ ω, cmi S (sites ω V) (sites ω D) (sites ω U) ∂law) =
      conditional (planeReading S) D U V := by
  have hi := integrable_sites S (hd.union hu)
  have hj := integrable_sites S (hd.union hv)
  have hk := integrable_sites S hd
  have hl := integrable_sites S ((hd.union hu).union hv)
  have he (ω : Circle × ℂ) :
      cmi S (sites ω V) (sites ω D) (sites ω U) = S (sites ω (D ∪ U)) +
      S (sites ω (D ∪ V)) - S (sites ω D) - S (sites ω (D ∪ U ∪ V)) := by
    rw [cmi_symm, cmi, sites_union (hd.union hu).bounded hv.bounded,
      sites_union hd.bounded hu.bounded, sites_union hd.bounded hv.bounded,
      Finset.union_comm (sites ω U) (sites ω D)]
  simp_rw [he]
  refine ⟨((hi.add hj).sub hk).sub hl, ?_⟩
  rw [conditional, planeReading_eq (hd.union hu), planeReading_eq (hd.union hv),
    planeReading_eq hd, planeReading_eq ((hd.union hu).union hv)]
  unfold Sweep.average
  have hij : Integrable (fun ω => S (sites ω (D ∪ U)) + S (sites ω (D ∪ V))) law := hi.add hj
  have hijk : Integrable (fun ω => S (sites ω (D ∪ U)) + S (sites ω (D ∪ V)) -
      S (sites ω D)) law := hij.sub hk
  rw [← integral_add hi hj, ← integral_sub hij hk, ← integral_sub hijk hl]

end UniqueCFT.Entropy.Sweep.Roll.Guard
end
