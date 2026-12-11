module

public import NonGaussianQFT.Grid.SourceFinite
public import NonGaussianQFT.Grid.Survival

/-! Local limits of the source-component functional. Convergence of avoidance
tests determines all finite-window observables by linearity. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

open Filter
open scoped Topology

/-- Infinite-volume source mass tested on `F`. Convergence on local tests is
established under the growth hypothesis used in the contradiction argument. -/
def sourceLimit (x y : Site) (F : Obs) : ℝ :=
  limUnder atTop fun D => source D x y F

variable (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
  (x y : Site) {F H : Obs}

include h

/-- The source mass of every local observable converges as the finite
domain exhausts the lattice, regardless of the shape of the domains. -/
theorem tendsto_source (hf : LocalObs F) :
    Tendsto (fun D => source D x y F) atTop (𝓝 (sourceLimit x y F)) := by
  apply tendsto_nhds_limUnder
  refine hf.induction_on (P := fun f => ∃ c, Tendsto (fun D => source D x y f) atTop (𝓝 c))
    ?_ ?_ ?_
  · intro W
    refine ⟨_, (tendsto_survival ν h W x y).congr' ?_⟩
    exact (eventually_ge_atTop W).mono fun _ hw => (source_avoids hw x y).symm
  · rintro c f ⟨a, ha⟩
    exact ⟨c * a, by simpa only [source_const_mul] using ha.const_mul c⟩
  · rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by simpa only [source_add] using ha.add hb⟩

theorem tendsto_source_box (hf : LocalObs F) :
    Tendsto (fun n => source (box n) x y F) atTop (𝓝 (sourceLimit x y F)) :=
  (tendsto_source ν h x y hf).comp (tendsto_atTop.mpr eventually_subset_box)

theorem sourceLimit_avoids (W : Finset Site) :
    sourceLimit x y (avoids W) = survivalLimit W x y := by
  refine tendsto_nhds_unique (tendsto_source ν h x y (LocalObs.avoids W))
    ((tendsto_survival ν h W x y).congr' ?_)
  exact (eventually_ge_atTop W).mono fun _ hw => (source_avoids hw x y).symm

theorem sourceLimit_one : sourceLimit x y (fun _ => 1) = spinCorrelation ν (y - x) := by
  refine tendsto_nhds_unique (tendsto_source ν h x y (LocalObs.const 1)) ?_
  simpa only [source_one] using tendsto_G ν x y

theorem sourceLimit_mono_on (hf : LocalObs F) (hh : LocalObs H)
    (hFH : ∀ K, x ∈ K → y ∈ K → F K ≤ H K) :
    sourceLimit x y F ≤ sourceLimit x y H :=
  le_of_tendsto_of_tendsto (tendsto_source ν h x y hf) (tendsto_source ν h x y hh)
    (.of_forall fun _ => source_mono_on fun K _ => hFH K)

theorem sourceLimit_mono (hf : LocalObs F) (hh : LocalObs H) (hFH : ∀ K, F K ≤ H K) :
    sourceLimit x y F ≤ sourceLimit x y H :=
  sourceLimit_mono_on ν h x y hf hh fun K _ _ => hFH K

theorem sourceLimit_nonneg (hf : LocalObs F) (hF : ∀ K, 0 ≤ F K) : 0 ≤ sourceLimit x y F :=
  ge_of_tendsto (tendsto_source ν h x y hf) (.of_forall fun _ => source_nonneg hF)

theorem sourceLimit_add (hf : LocalObs F) (hh : LocalObs H) :
    sourceLimit x y (fun K => F K + H K) = sourceLimit x y F + sourceLimit x y H := by
  refine tendsto_nhds_unique (tendsto_source ν h x y (hf.add hh)) ?_
  simpa only [source_add] using (tendsto_source ν h x y hf).add (tendsto_source ν h x y hh)

theorem sourceLimit_sub (hf : LocalObs F) (hh : LocalObs H) :
    sourceLimit x y (fun K => F K - H K) = sourceLimit x y F - sourceLimit x y H := by
  refine tendsto_nhds_unique (tendsto_source ν h x y (hf.sub hh)) ?_
  exact ((tendsto_source ν h x y hf).sub (tendsto_source ν h x y hh)).congr'
    (.of_forall fun D => (map_sub (source D x y) F H).symm)

theorem sourceLimit_const_mul (c : ℝ) (hf : LocalObs F) :
    sourceLimit x y (fun K => c * F K) = c * sourceLimit x y F := by
  refine tendsto_nhds_unique (tendsto_source ν h x y (hf.const_mul c)) ?_
  simpa only [source_const_mul] using (tendsto_source ν h x y hf).const_mul c

theorem sourceLimit_mul_const (c : ℝ) (hf : LocalObs F) :
    sourceLimit x y (fun K => F K * c) = sourceLimit x y F * c := by
  simpa only [mul_comm c] using sourceLimit_const_mul ν h x y c hf

theorem sourceLimit_const (c : ℝ) : sourceLimit x y (fun _ => c) = c * spinCorrelation ν (y - x) := by
  simpa only [mul_one, sourceLimit_one ν h] using
    sourceLimit_const_mul ν h x y c (LocalObs.const 1)

theorem sourceLimit_sum {ι : Type*} (S : Finset ι) (f : ι → Obs) (hf : ∀ i ∈ S, LocalObs (f i)) :
    sourceLimit x y (fun K => ∑ i ∈ S, f i K) = ∑ i ∈ S, sourceLimit x y (f i) := by
  refine tendsto_nhds_unique (tendsto_source ν h x y (LocalObs.sum S f hf)) ?_
  simpa only [source_sum] using tendsto_finsetSum S fun i hi => tendsto_source ν h x y (hf i hi)

/-- Translating the observed component is equivalent to translating both
source labels. The identity on avoidance tests extends to their linear span. -/
theorem sourceLimit_translate (z : Site) (hf : LocalObs F) :
    sourceLimit x y (fun K => F (translate z K)) = sourceLimit (x + z) (y + z) F := by
  suffices LocalObs F ∧
      sourceLimit x y (fun K => F (translate z K)) = sourceLimit (x + z) (y + z) F from this.2
  refine hf.induction_on (P := fun f => LocalObs f ∧
    sourceLimit x y (fun K => f (translate z K)) = sourceLimit (x + z) (y + z) f) ?_ ?_ ?_
  · intro W
    refine ⟨LocalObs.avoids W, ?_⟩
    simp only [avoids_translate, sourceLimit_avoids ν h]
    simpa only [translate_translate, neg_add_cancel, translate_zero] using
      (survivalLimit_translate ν h z (translate (-z) W) x y).symm
  · rintro c f ⟨hf, he⟩
    exact ⟨hf.const_mul c, by rw [sourceLimit_const_mul ν h x y c (hf.translate z),
      sourceLimit_const_mul ν h _ _ c hf, he]⟩
  · rintro f g ⟨hf, he⟩ ⟨hg, he'⟩
    exact ⟨hf.add hg, by rw [sourceLimit_add ν h x y (hf.translate z) (hg.translate z),
      sourceLimit_add ν h _ _ hf hg, he, he']⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
end
