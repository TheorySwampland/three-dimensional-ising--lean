module

public import UniqueCFT.Entropy.Loop.TorqueInside

/-! Flux produced by advancing a horizontal graph one lattice unit
through an infinitely long strip. Only a bounded height interval is
active. The upper and lower endpoints of the observation length are
removed independently. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Flux

open Set MeasureTheory Filter TwoSided
open scoped Topology

variable {S : Finset Site → ℝ} {M Y C : ℝ} {U V : Set ℝ} {f : ℝ → ℝ}
    {A B : Set ℂ} {t : ℂ → ℝ}

def window (Y : ℝ) := {z : ℂ | |z.im| < Y}

theorem measurable_window (Y : ℝ) : MeasurableSet (window Y) :=
  measurableSet_lt (Complex.continuous_im.abs.measurable) measurable_const

def past (B : Set ℂ) (a : ℝ) := {z | z + (a : ℂ) ∈ B}

theorem measurable_past (hb : MeasurableSet B) (a : ℝ) :
    MeasurableSet (past B a) := hb.preimage (measurable_id'.add measurable_const)

theorem translated (ht : TranslationInvariant S) (hb : MeasurableSet B) (Y a b : ℝ) :
    cost S Y a (b+1) B = average S (past B 1 ∩ slab Y (a+1) b) := by
  symm
  refine average_translate ht (clip_window (window_strip _ _ _) hb)
    (clip_window (window_strip _ _ _) (measurable_past hb _)) (1 : ℂ) ?_
  intro z
  simp only [slab,mem_inter_iff,mem_strip,past,mem_ofPred,Complex.ofReal_one,add_comm z,
    Complex.add_im,Complex.one_im,zero_add,Complex.add_re,Complex.one_re]
  grind

def active (f : ℝ → ℝ) (U : Set ℝ) (Y : ℝ) := {z : ℂ |
  z.im ∈ U ∧ |z.im| < Y ∧ z.re ∈ Ioc (f z.im - 1) (f z.im)}

theorem active_window (hu : MeasurableSet U) (hf : Measurable f)
    (hC : ∀ y, |y| < Y → |f y| < C) : Window (active f U Y) := by
  have hm := hf.comp Complex.measurable_im
  refine ⟨(Complex.measurable_im hu).inter ((measurable_window Y).inter
    ((measurableSet_lt (hm.sub measurable_const) Complex.measurable_re).inter
      (measurableSet_le Complex.measurable_re hm))),
      (window_strip Y (-(C+1)) C).bounded.subset ?_⟩
  rintro z ⟨_,hy,h₁,h₂⟩
  have hh := abs_lt.mp (hC _ hy)
  exact ⟨hy,by linarith,by linarith⟩

def clock (f : ℝ → ℝ) (z : ℂ) := f z.im - z.re

def horizontal (f : ℝ → ℝ) (U V : Set ℝ) : Set ℂ :=
  {z | z.im ∈ V ∨ (z.im ∈ U ∧ f z.im < z.re)}

theorem measurable_horizontal (hf : Measurable f) (hu : MeasurableSet U)
    (hv : MeasurableSet V) : MeasurableSet (horizontal f U V) :=
  (Complex.measurable_im hv).union ((Complex.measurable_im hu).inter (measurable_chart hf))

theorem disjoint_active (h : Disjoint U V) (Y : ℝ) (f : ℝ → ℝ) :
    Disjoint (active f U Y) (horizontal f U V ∩ window Y) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨hz,_,_,hle⟩ ⟨hv,_⟩
  exact hv.elim (Set.disjoint_left.mp h hz) (fun ha => hle.not_gt ha.2)

theorem unite_active (Y : ℝ) (f : ℝ → ℝ) (U V : Set ℝ) :
    (horizontal f U V ∩ window Y) ∪ active f U Y = past (horizontal f U V) 1 ∩ window Y := by
  ext z
  simp only [mem_union,mem_inter_iff,horizontal,window,active,mem_Ioc,mem_ofPred,past,
    Complex.add_im,Complex.ofReal_im,add_zero,Complex.add_re,Complex.ofReal_re]
  grind

theorem past_history {z : ℂ} (hz : z ∈ active f U Y) :
    history (active f U Y) (horizontal f U V ∩ window Y) (clock f) z =
      past (horizontal f U V) (clock f z) ∩ window Y := by
  ext w
  obtain ⟨_,_,h₁,h₂⟩ := hz
  simp only [history,mem_union,mem_inter_iff,horizontal,window,active,mem_Ioc,mem_ofPred,past,
    Complex.add_im,Complex.ofReal_im,add_zero,Complex.add_re,Complex.ofReal_re,clock]
  grind

def exhaust (Y : ℝ) (p : ℕ × ℕ) := slab Y ((p.1 : ℝ)+1) p.2

theorem exhaust_mem (Y : ℝ) {z : ℂ} (hz : z ∈ window Y) :
    ∀ᶠ p in (atTop : Filter (ℕ × ℕ)), z ∈ exhaust Y p := by
  obtain ⟨n,hn⟩ := exists_nat_gt |z.re|
  filter_upwards [eventually_ge_atTop (n,n)] with p hp
  have h₁ : (n : ℝ) ≤ p.1 := Nat.cast_le.mpr hp.1
  have h₂ : (n : ℝ) ≤ p.2 := Nat.cast_le.mpr hp.2
  exact ⟨hz,by linarith only [h₁,(abs_lt.mp hn).1],by linarith only [h₂,(abs_lt.mp hn).2]⟩

theorem exhaust_cover (ha : Window A) (hx : A ⊆ window Y) :
    ∀ᶠ p in (atTop : Filter (ℕ × ℕ)), A ⊆ exhaust Y p := by
  obtain ⟨R,hR⟩ := ha.bounded.exists_norm_le
  obtain ⟨n,hn⟩ := exists_nat_gt R
  filter_upwards [eventually_ge_atTop (n,n)] with p hp z hz
  have h₁ : (n : ℝ) ≤ p.1 := Nat.cast_le.mpr hp.1
  have h₂ : (n : ℝ) ≤ p.2 := Nat.cast_le.mpr hp.2
  have hh := abs_lt.mp (((Complex.abs_re_le_norm z).trans (hR z hz)).trans_lt hn)
  exact ⟨hx hz,by linarith only [h₁,hh.1],by linarith only [h₂,hh.2]⟩

theorem tendsto_sweep (hs : Submodular S) (ht : TranslationInvariant S)
    (hm : SiteBound S M) (ha : Window A) (hb : MeasurableSet B) (hd : Disjoint A B)
    (hf : Measurable t) (hu : Untied A t) (hx : B ∪ A ⊆ window Y) :
    Tendsto (fun p => average S ((B ∪ A) ∩ exhaust Y p) - average S (B ∩ exhaust Y p))
      atTop (𝓝 (∫ z in A, inside S (history A B t z) z)) := by
  have : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.mpr ha.bounded.measure_lt_top.ne
  have hw (p) : Window (exhaust Y p) := window_strip _ _ _
  have hh := measurable_history ha.measurable hb hf
  have hh' (z : ℂ) : MeasurableSet (history A B t z) :=
    (measurable_const.prodMk measurable_id') hh
  have hl : Tendsto (fun p => ∫ z in A, inside S (history A B t z ∩ exhaust Y p) z)
      atTop (𝓝 (∫ z in A, inside S (history A B t z) z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    · refine Eventually.of_forall fun p =>
        (measurable_inside S (K := fun z => history A B t z ∩ exhaust Y p)
          (hh.inter (measurable_snd (hw p).measurable)) measurable_id').aestronglyMeasurable
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by
        rw [Real.norm_eq_abs]; exact inside_bound hm _ _
    · exact integrable_const _
    refine Eventually.of_forall fun z => tendsto_inside hs hm
      (fun p => (hh' z).inter (hw p).measurable) (Eventually.of_forall fun _ => inter_subset_left)
        (fun w hw' => ?_) z
    have hy : w ∈ window Y := hx (hw'.imp_right And.left)
    exact (exhaust_mem Y hy).mono fun _ hh => ⟨hw',hh⟩
  refine hl.congr' ?_
  filter_upwards [exhaust_cover ha (subset_union_right.trans hx)] with p hp
  rw [sweep_clip hs ht hm ha hb hd hf hu (hw p) hp]
  exact integral_congr_ae (Eventually.of_forall fun z =>
    inside_finite hs hm (clip_window (hw p) (hh' z)) z)

end UniqueCFT.Entropy.Sweep.Flux
end
