module

public import NonGaussianQFT.Grid.Tight

/-! The surviving correlation converges independently of the exhaustion.
For a fixed disclosed set the vacuum ratio and the correlation converge by
monotonicity in opposite directions. The shell bound controls all omitted
sets uniformly in the ambient domain. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

open Filter
open scoped Topology

/-- Deleting more sites can only decrease the ratio. Intersecting the deletion
set with the smaller domain removes any containment requirement. -/
theorem antitone_Z_sdiff_ratio (U : Finset Site) :
    Antitone (fun D => Z (D \ U) / Z D) := by
  intro D E h
  have he : D \ (U ∩ D) = D \ U := by ext; simp
  calc
    _ ≤ Z (E \ (U ∩ D)) / Z E :=
      div_le_div_of_nonneg_right (Z_mono (Finset.sdiff_subset_sdiff_right E
        Finset.inter_subset_left)) (Z_pos _).le
    _ ≤ Z (D \ (U ∩ D)) / Z D := Z_sdiff_ratio_antitone Finset.inter_subset_right h
    _ = _ := by rw [he]

theorem tendsto_Z_sdiff_ratio (U : Finset Site) :
    Tendsto (fun D => Z (D \ U) / Z D) atTop (𝓝 (⨅ D, Z (D \ U) / Z D)) := by
  refine tendsto_atTop_ciInf (antitone_Z_sdiff_ratio U) ⟨0, ?_⟩
  rintro _ ⟨D, rfl⟩
  exact div_nonneg (Z_pos _).le (Z_pos _).le

/-- The free correlation on a lattice with a fixed set of holes increases
to its supremum over finite domains. -/
theorem tendsto_G_sdiff (ν : CriticalState) (U : Finset Site) (x y : Site) :
    Tendsto (fun D => G (D \ U) x y) atTop (𝓝 (⨆ D, G (D \ U) x y)) := by
  refine tendsto_atTop_ciSup (fun _ _ h => G_mono (Finset.sdiff_subset_sdiff_left U h) x y)
    ⟨spinCorrelation ν (y - x), ?_⟩
  rintro _ ⟨D, rfl⟩
  exact G_le_spinCorrelation ν _ _ _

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

/-- Each surviving graph is an induced subdomain. Marks outside the domain
give an empty sum and hence zero surviving correlation. -/
theorem survival_le_G (D W : Finset Site) (x y : Site) : survival D W x y ≤ G D x y := by
  unfold survival
  by_cases hw : W ⊆ D
  · rw [← one_mul (G D x y), ← sum_vacancy hw, Finset.sum_mul]
    exact Finset.sum_le_sum fun U _ => mul_le_mul_of_nonneg_left
      (G_mono Finset.sdiff_subset _ _) (vacancy_nonneg _ _ _)
  · rw [Finset.sum_eq_zero]
    · exact G_nonneg _ _ _
    · intro U hu
      obtain ⟨hu, hwU⟩ := Finset.mem_filter.mp hu
      exact (hw (hwU.trans (Finset.mem_powerset.mp hu))).elim

/-- Limit over all finite domains, with convergence proved below under the
hypothesis used in the power-gain contradiction. -/
def survivalLimit (W : Finset Site) (x y : Site) : ℝ :=
  limUnder atTop fun D => survival D W x y

/-- A fixed truncation is convergent and approximates the surviving
correlation uniformly on all domains containing the truncation box. -/
theorem tendsto_survival (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
    (W : Finset Site) (x y : Site) :
    Tendsto (fun D => survival D W x y) atTop (𝓝 (survivalLimit W x y)) := by
  refine tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.mp ?_)
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε hε
  have htail := (tendsto_shell_bubble ν h W).mul_const (spinCorrelation ν (y - x))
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

/-- Any exhaustion has the same surviving correlation limit. -/
theorem tendsto_survival_of_exhaustion (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
    {ι : Type*} {l : Filter ι} {D : ι → Finset Site} (hex : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ D i)
    (W : Finset Site) (x y : Site) :
    Tendsto (fun i => survival (D i) W x y) l (𝓝 (survivalLimit W x y)) :=
  (tendsto_survival ν h W x y).comp (tendsto_atTop.mpr hex)

theorem survivalLimit_nonneg (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
    (W : Finset Site) (x y : Site) : 0 ≤ survivalLimit W x y :=
  ge_of_tendsto (tendsto_survival ν h W x y) (.of_forall fun D => survival_nonneg D W x y)

theorem survivalLimit_le_spinCorrelation (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
    (W : Finset Site) (x y : Site) : survivalLimit W x y ≤ spinCorrelation ν (y - x) :=
  le_of_tendsto_of_tendsto (tendsto_survival ν h W x y) (tendsto_G ν x y)
    (.of_forall fun D => survival_le_G D W x y)

/-- Translation preserves the filter of finite-domain exhaustions. -/
theorem tendsto_translate (z : Site) : Tendsto (translate z) atTop atTop := by
  refine tendsto_atTop.mpr fun S => ?_
  filter_upwards [eventually_ge_atTop (translate (-z) S)] with D h
  simpa only [translate_translate, neg_add_cancel, translate_zero] using translate_mono z h

/-- Translation covariance survives the infinite-volume limit because
translated domains still exhaust the lattice. -/
theorem survivalLimit_translate (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
    (z : Site) (W : Finset Site) (x y : Site) :
    survivalLimit (translate z W) (x + z) (y + z) = survivalLimit W x y := by
  have ht := (tendsto_survival ν h (translate z W) (x + z) (y + z)).comp (tendsto_translate z)
  simp only [Function.comp_def, survival_translate] at ht
  exact tendsto_nhds_unique ht (tendsto_survival ν h W x y)

theorem survivalLimit_translate_sub (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
    (z : Site) (W : Finset Site) (x y : Site) :
    survivalLimit (translate z W) x y = survivalLimit W (x - z) (y - z) := by
  simpa only [sub_add_cancel] using survivalLimit_translate ν h z W (x - z) (y - z)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
end
