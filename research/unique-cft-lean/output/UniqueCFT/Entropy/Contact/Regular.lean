module

public import UniqueCFT.Entropy.Contact.Radius

/-! At every regular radius, enlarge each finite probe at a continuity
point of the thickening parameter. Approaching from above through
rational thickenings and then increasing the disk gives the required
two-variable upper comparison. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Filter Metric Set
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {r a b : ℝ}

private theorem exists_regular {d : ℝ} {f : ℝ → ℝ} (hd : 0 < d)
    (hm : MonotoneOn f (Ioo 0 d)) : ∃ e ∈ Ioo 0 d, ContinuousAt f e := by
  by_contra h
  have hz := hm.countable_not_continuousWithinAt.measure_zero volume
  apply (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hd)).ne'
  apply measure_mono_null _ hz
  intro e he
  exact ⟨he,fun hc => h ⟨e,he,hc.continuousAt (isOpen_Ioo.mem_nhds he)⟩⟩

private theorem exists_larger_rational {e : ℝ} {P : ℝ → Prop} (hp : ∀ᶠ x in 𝓝 e, P x) :
    ∃ q : ℚ, e < (q : ℝ) ∧ P q := by
  obtain ⟨b,hb,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (mem_nhdsWithin_of_mem_nhds hp)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show e < b from hb)
  exact ⟨q,hq,hs ⟨hq,hq'⟩⟩

theorem RegularRadius.exists_probe (h : RegularRadius Ω M r) (hΩ : ‖Ω‖ = 1)
    (hm : Monotone M) (hf : DiskFinite Ω M) (hr : 0 < r) {p : ProbeIndex}
    (hp : closure (probeBase p) ⊆ openWing r a b) :
    ∃ P : Set ℂ, IsOpen P ∧ probeBase p ⊆ P ∧ closure P ⊆ openWing r a b ∧
      RegularProbe Ω M r P := by
  have ho : IsOpen (openWing r a b) := (isOpen_tube _ _ _).sdiff isClosed_closedBall
  obtain ⟨d,hd,hi⟩ := exists_inside_thickening ho (window_openWing _ _ _).bounded hp
  let U (e : ℝ) := thickening e (probeBase p)
  have hu (e : ℝ) (he : e < d) : DiskProbe r (U e) :=
    ⟨hr,isOpen_thickening,a,b,hi _ he⟩
  have hmono : MonotoneOn (fun e => diskReading Ω M r (U e)) (Ioo 0 d) :=
    fun _ _ _ he hle => hf.mono hΩ hm (hu _ he.2) le_rfl (thickening_mono hle _)
  obtain ⟨e,he,hc⟩ := exists_regular hd hmono
  refine ⟨U e,isOpen_thickening,self_subset_thickening he.1 _,hi _ he.2,?_⟩
  intro y hy
  obtain ⟨q,hq,hqd,hqy⟩ := exists_larger_rational
    ((eventually_lt_nhds he.2).and (hc.tendsto.eventually_lt_const hy))
  have hdq := hu _ hqd
  have hlt : ∀ᶠ t in 𝓝 r, diskReading Ω M t (U q) < y := (h p q hdq).tendsto.eventually_lt_const hqy
  have ht : ∀ᶠ t in 𝓝[>] r, r < t ∧ DiskProbe t (U q) ∧ diskReading Ω M t (U q) < y :=
    (show ∀ᶠ t in 𝓝[>] r, r < t from self_mem_nhdsWithin).and
      ((hdq.eventually.and hlt).filter_mono nhdsWithin_le_nhds)
  obtain ⟨t,ht',hs,hz⟩ := ht.exists
  exact ⟨t,U q,ht',thickening_inside (he.1.trans hq) hq _,hs,hz⟩

theorem RegularRadius.exhaustion (h : RegularRadius Ω M r) (hΩ : ‖Ω‖ = 1)
    (hm : Monotone M) (hf : DiskFinite Ω M) (hr : 0 < r) (a b : ℝ) :
    ∃ U : ℕ → Set ℂ, OpenExhaustion (openWing r a b) U ∧ ∀ n, RegularProbe Ω M r (U n) := by
  obtain ⟨p,hp⟩ := exists_probe_exhaustion
    (show IsOpen (openWing r a b) from (isOpen_tube _ _ _).sdiff isClosed_closedBall)
  choose U ho hs hi hh using fun n => h.exists_probe hΩ hm hf hr (p := p n) (hp.inside n)
  exact ⟨U,hp.enlarge ho hs hi,hh⟩

end UniqueCFT.Entropy.Sweep
end
