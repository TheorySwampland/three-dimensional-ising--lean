module

public import IsingI.Prefix.Shell
public import NonGaussianQFT.Grid.Compare
public import NonGaussianQFT.Grid.Source

/-! Survival, comparison and local source limits under the shell condition.
This adapts NonGaussianQFT.Grid.{Survival, Compare, Source}. The finite
probabilities and limiting observables are those of the original modules.
Only the uniform truncation argument uses shell decay. -/

@[expose] public section
noncomputable section
open IsingI.Prefix

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

open Filter
open scoped Topology

/-- A finite sum retaining only disclosures contained in `B`. -/
private def truncated (B W : Finset Site) (x y : Site) (D : Finset Site) : ℝ :=
  ∑ U ∈ B.powerset with W ⊆ U, vacancy D W U * G (D \ U) x y

private theorem exists_tendsto_truncated (ν : CriticalState) (B W : Finset Site) (x y : Site) :
    ∃ c : ℝ, Tendsto (truncated B W x y) atTop (𝓝 c) := by
  exact ⟨_, tendsto_finsetSum (B.powerset.filter fun U => W ⊆ U) fun U _ =>
    (((tendsto_Z_sdiff_ratio U).pow 2).const_mul (block U W)).mul
      (tendsto_G_sdiff ν U x y)⟩

/-- Uniform truncation error. The infinite-volume correlation controls the
surviving correlation term by term. -/
private theorem dist_truncated_le (ν : CriticalState) {D W : Finset Site} {m : ℕ}
    (hw : W ⊆ box m) (hd : box m ⊆ D) (x y : Site) :
    dist (survival D W x y) (truncated (box m) W x y D) ≤
      (∑ w ∈ W, ∑ z ∈ susceptibilityShell (m+1), spinCorrelation ν (z - w)^2) *
        spinCorrelation ν (y - x) := by
  have hfilter : ((D.powerset.filter fun U => W ⊆ U).filter fun U => U ⊆ box m) =
      ((box m).powerset.filter fun U => W ⊆ U) := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hd, h.2⟩, h.1⟩⟩
  rw [Real.dist_eq, survival, truncated, ← hfilter, Finset.sum_filter (fun U => U ⊆ box m),
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (vacancy_tail_le ν hw (hw.trans hd)) (ν.spinCorrelation_nonneg _)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun U _ => ?_
  by_cases hu : U ⊆ box m
  · simp [hu]
  · rw [ite_eq_right hu, sub_zero, ite_eq_right hu, mul_one,
      abs_of_nonneg (mul_nonneg (vacancy_nonneg _ _ _) (G_nonneg _ _ _))]
    exact mul_le_mul_of_nonneg_left (G_le_spinCorrelation ν _ _ _) (vacancy_nonneg _ _ _)

/-- A fixed truncation is convergent and approximates the surviving
correlation uniformly on all domains containing the truncation box. -/
theorem tendsto_survival_of_shell (ν : CriticalState) (h : VanishingShell ν)
    (W : Finset Site) (x y : Site) :
    Tendsto (fun D => survival D W x y) atTop (𝓝 (survivalLimit W x y)) := by
  refine tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.mp ?_)
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε hε
  have htail := (h W).mul_const (spinCorrelation ν (y - x))
  rw [zero_mul] at htail
  obtain ⟨m, hw, hm⟩ := ((eventually_subset_box W).and
    (htail.eventually_lt_const (show 0 < ε / 4 by positivity))).exists
  obtain ⟨c, hc⟩ := exists_tendsto_truncated ν (box m) W x y
  refine ⟨Metric.ball c (ε/2), ?_, ?_⟩
  · rw [Filter.mem_map]
    filter_upwards [eventually_ge_atTop (box m), Metric.tendsto_nhds.mp hc (ε/4)
      (by positivity)] with D hd hD
    change dist (survival D W x y) c < ε/2
    refine (dist_triangle _ (truncated (box m) W x y D) _).trans_lt ?_
    linarith only [(dist_truncated_le ν hw hd x y).trans_lt hm, hD]
  · intro a ha b hb
    rw [Metric.mem_ball] at ha hb
    exact (dist_triangle_right a b c).trans_lt (by linarith only [ha, hb])

/-- Translation covariance survives the infinite-volume limit because
translated domains still exhaust the lattice. -/
theorem survivalLimit_translate_of_shell (ν : CriticalState) (h : VanishingShell ν)
    (z : Site) (W : Finset Site) (x y : Site) :
    survivalLimit (translate z W) (x + z) (y + z) = survivalLimit W x y := by
  have ht := (tendsto_survival_of_shell ν h (translate z W) (x + z) (y + z)).comp (tendsto_translate z)
  simp only [Function.comp_def, survival_translate] at ht
  exact tendsto_nhds_unique ht (tendsto_survival_of_shell ν h W x y)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

open Filter
open scoped Topology

theorem tendsto_survival_box_of_shell (ν : CriticalState) (h : VanishingShell ν)
    (W : Finset Site) (x y : Site) :
    Tendsto (fun r => survival (box r) W x y) atTop (𝓝 (survivalLimit W x y)) :=
  (tendsto_survival_of_shell ν h W x y).comp (tendsto_atTop.mpr eventually_subset_box)

private theorem tendsto_pin_sum (ν : CriticalState) (i : Fin 3) (W : Finset Site) :
    Tendsto (fun r => 2 * ∑ w ∈ W, G (box r) w (reflectSite i w)) atTop
      (𝓝 (2 * ∑ w ∈ W, spinCorrelation ν (reflectSite i w - w))) :=
  (tendsto_finsetSum W fun w _ => tendsto_G_box ν w (reflectSite i w)).const_mul 2

/-- A strict upper bound on the limiting comparison controls the finite
pin-and-avoid event in every sufficiently large box. -/
theorem attached_avoid_eventually_lt_of_shell (ν : CriticalState) (h : VanishingShell ν)
    (i : Fin 3) {W : Finset Site} {x : Site} {C : ℝ}
    (hw : ∀ w ∈ W, 0 < w i) (hx : 0 < x i)
    (hC : survivalLimit W x (reflectSite i x) + spinCorrelation ν (reflectSite i x - x) *
      (2 * ∑ w ∈ W, spinCorrelation ν (reflectSite i w - w)) < C) :
    ∀ᶠ r in atTop, attached r i (fun A => if x ∈ A ∧ Disjoint A W then 1 else 0) < C := by
  have ht := (tendsto_survival_box_of_shell ν h W x (reflectSite i x)).add
    ((tendsto_G_box ν x (reflectSite i x)).mul (tendsto_pin_sum ν i W))
  filter_upwards [eventually_subset_box W, eventually_subset_box {x},
    ht.eventually_lt_const hC] with r hW hX hr
  exact (attached_avoid_le r i hW hw (Finset.singleton_subset_iff.mp hX) hx).trans_lt hr

/-- Move an endpoint opposite a fixed set of marks. Both ordinary
correlations and the surviving correlations pass to their box limits. -/
theorem survivalLimit_move_of_shell (ν : CriticalState) (h : VanishingShell ν)
    (i : Fin 3) {W : Finset Site} {x y z : Site}
    (hw : ∀ w ∈ W, 0 < w i) (hx : 0 < x i) (hy : 0 < y i) (hz : 0 < z i) :
    |survivalLimit W x (reflectSite i y) - survivalLimit W x (reflectSite i z)| ≤
      Real.sqrt (spinCorrelation ν (reflectSite i x - x) *
        (spinCorrelation ν (reflectSite i y - y) + spinCorrelation ν (reflectSite i z - z) -
          2 * spinCorrelation ν (reflectSite i z - y))) +
        (spinCorrelation ν (reflectSite i y - x) + spinCorrelation ν (reflectSite i z - x)) *
          (2 * ∑ w ∈ W, spinCorrelation ν (reflectSite i w - w)) := by
  have hs (a : Site) := tendsto_survival_box_of_shell ν h W x (reflectSite i a)
  have hg (a b : Site) := tendsto_G_box ν a (reflectSite i b)
  have hq := ((hg y y).add (hg z z)).sub ((hg y z).const_mul 2)
  have he := ((hg x y).add (hg x z)).mul (tendsto_pin_sum ν i W)
  refine le_of_tendsto_of_tendsto (((hs y).sub (hs z)).abs)
    (((hg x x).mul hq).sqrt.add he) ?_
  filter_upwards [eventually_subset_box W, eventually_subset_box {x, y, z}] with r hW hr
  exact survival_move r i hW hw (hr (by simp)) (hr (by simp)) (hr (by simp)) hx hy hz

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

open Filter
open scoped Topology

variable (ν : CriticalState) (h : VanishingShell ν)
  (x y : Site) {F H : Obs}

include h

/-- The source mass of every local observable converges as the finite
domain exhausts the lattice, regardless of the shape of the domains. -/
theorem tendsto_source_of_shell (hf : LocalObs F) :
    Tendsto (fun D => source D x y F) atTop (𝓝 (sourceLimit x y F)) := by
  apply tendsto_nhds_limUnder
  refine hf.induction_on (P := fun f => ∃ c, Tendsto (fun D => source D x y f) atTop (𝓝 c))
    ?_ ?_ ?_
  · intro W
    refine ⟨_, (tendsto_survival_of_shell ν h W x y).congr' ?_⟩
    exact (eventually_ge_atTop W).mono fun _ hw => (source_avoids hw x y).symm
  · rintro c f ⟨a, ha⟩
    exact ⟨c * a, by simpa only [source_const_mul] using ha.const_mul c⟩
  · rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by simpa only [source_add] using ha.add hb⟩

theorem sourceLimit_avoids_of_shell (W : Finset Site) :
    sourceLimit x y (avoids W) = survivalLimit W x y := by
  refine tendsto_nhds_unique (tendsto_source_of_shell ν h x y (LocalObs.avoids W))
    ((tendsto_survival_of_shell ν h W x y).congr' ?_)
  exact (eventually_ge_atTop W).mono fun _ hw => (source_avoids hw x y).symm

theorem sourceLimit_one_of_shell : sourceLimit x y (fun _ => 1) = spinCorrelation ν (y - x) := by
  refine tendsto_nhds_unique (tendsto_source_of_shell ν h x y (LocalObs.const 1)) ?_
  simpa only [source_one] using tendsto_G ν x y

theorem sourceLimit_mono_on_of_shell (hf : LocalObs F) (hh : LocalObs H)
    (hFH : ∀ K, x ∈ K → y ∈ K → F K ≤ H K) :
    sourceLimit x y F ≤ sourceLimit x y H :=
  le_of_tendsto_of_tendsto (tendsto_source_of_shell ν h x y hf) (tendsto_source_of_shell ν h x y hh)
    (.of_forall fun _ => source_mono_on fun K _ => hFH K)

theorem sourceLimit_mono_of_shell (hf : LocalObs F) (hh : LocalObs H) (hFH : ∀ K, F K ≤ H K) :
    sourceLimit x y F ≤ sourceLimit x y H :=
  sourceLimit_mono_on_of_shell ν h x y hf hh fun K _ _ => hFH K

theorem sourceLimit_nonneg_of_shell (hf : LocalObs F) (hF : ∀ K, 0 ≤ F K) : 0 ≤ sourceLimit x y F :=
  ge_of_tendsto (tendsto_source_of_shell ν h x y hf) (.of_forall fun _ => source_nonneg hF)

theorem sourceLimit_add_of_shell (hf : LocalObs F) (hh : LocalObs H) :
    sourceLimit x y (fun K => F K + H K) = sourceLimit x y F + sourceLimit x y H := by
  refine tendsto_nhds_unique (tendsto_source_of_shell ν h x y (hf.add hh)) ?_
  simpa only [source_add] using (tendsto_source_of_shell ν h x y hf).add (tendsto_source_of_shell ν h x y hh)

theorem sourceLimit_sub_of_shell (hf : LocalObs F) (hh : LocalObs H) :
    sourceLimit x y (fun K => F K - H K) = sourceLimit x y F - sourceLimit x y H := by
  refine tendsto_nhds_unique (tendsto_source_of_shell ν h x y (hf.sub hh)) ?_
  exact ((tendsto_source_of_shell ν h x y hf).sub (tendsto_source_of_shell ν h x y hh)).congr'
    (.of_forall fun D => (map_sub (source D x y) F H).symm)

theorem sourceLimit_const_mul_of_shell (c : ℝ) (hf : LocalObs F) :
    sourceLimit x y (fun K => c * F K) = c * sourceLimit x y F := by
  refine tendsto_nhds_unique (tendsto_source_of_shell ν h x y (hf.const_mul c)) ?_
  simpa only [source_const_mul] using (tendsto_source_of_shell ν h x y hf).const_mul c

theorem sourceLimit_mul_const_of_shell (c : ℝ) (hf : LocalObs F) :
    sourceLimit x y (fun K => F K * c) = sourceLimit x y F * c := by
  simpa only [mul_comm c] using sourceLimit_const_mul_of_shell ν h x y c hf

theorem sourceLimit_sum_of_shell {ι : Type*} (S : Finset ι) (f : ι → Obs) (hf : ∀ i ∈ S, LocalObs (f i)) :
    sourceLimit x y (fun K => ∑ i ∈ S, f i K) = ∑ i ∈ S, sourceLimit x y (f i) := by
  refine tendsto_nhds_unique (tendsto_source_of_shell ν h x y (LocalObs.sum S f hf)) ?_
  simpa only [source_sum] using tendsto_finsetSum S fun i hi => tendsto_source_of_shell ν h x y (hf i hi)

/-- Translating the observed component is equivalent to translating both
source labels. The identity on avoidance tests extends to their linear span. -/
theorem sourceLimit_translate_of_shell (z : Site) (hf : LocalObs F) :
    sourceLimit x y (fun K => F (translate z K)) = sourceLimit (x + z) (y + z) F := by
  suffices LocalObs F ∧
      sourceLimit x y (fun K => F (translate z K)) = sourceLimit (x + z) (y + z) F from this.2
  refine hf.induction_on (P := fun f => LocalObs f ∧
    sourceLimit x y (fun K => f (translate z K)) = sourceLimit (x + z) (y + z) f) ?_ ?_ ?_
  · intro W
    refine ⟨LocalObs.avoids W, ?_⟩
    simp only [avoids_translate, sourceLimit_avoids_of_shell ν h]
    simpa only [translate_translate, neg_add_cancel, translate_zero] using
      (survivalLimit_translate_of_shell ν h z (translate (-z) W) x y).symm
  · rintro c f ⟨hf, he⟩
    exact ⟨hf.const_mul c, by rw [sourceLimit_const_mul_of_shell ν h x y c (hf.translate z),
      sourceLimit_const_mul_of_shell ν h _ _ c hf, he]⟩
  · rintro f g ⟨hf, he⟩ ⟨hg, he'⟩
    exact ⟨hf.add hg, by rw [sourceLimit_add_of_shell ν h x y (hf.translate z) (hg.translate z),
      sourceLimit_add_of_shell ν h _ _ hf hg, he, he']⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

end
