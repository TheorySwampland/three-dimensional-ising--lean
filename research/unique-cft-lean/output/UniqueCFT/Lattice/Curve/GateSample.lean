module

public import UniqueCFT.Lattice.Curve.GateFee
public import UniqueCFT.Lattice.Curve.Seam
public import UniqueCFT.Lattice.PlanePinConvergence
public import UniqueCFT.Entropy.Curve.PinAverage
import UniqueCFT.Lattice.ContactTransfer.Margin

/-! Sampling in finite volume uses the original physical coordinates.
Every null seam is missed simultaneously by all the sites of almost
every frame, even if the seam is not a measurable set. The frame is
held fixed in the thermodynamic limit with a common spin record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.Gate

open Set Metric Filter MeasureTheory Inner.Polygon.Rectangle QFTModel.Ising3D
open scoped Topology

variable {N : ℝ} {P B U V A : Set ℂ}

theorem avoid_null (hN : 0 < N) (h : volume A = 0) :
    ∀ᵐ ω ∂law, ∀ i, coord N ω i ∉ A := by
  let D (n : ℕ) := toMeasurable volume A ∩ ball 0 (n:ℝ)
  have hw (n) : Window (D n) :=
    ⟨(measurableSet_toMeasurable _ _).inter isOpen_ball.measurableSet,
      isBounded_ball.subset inter_subset_right⟩
  have ht (n) : D n =ᵐ[volume] (∅ : Set ℂ) := by
    apply ae_eq_set.mpr
    rw [sdiff_empty,empty_sdiff,measure_empty]
    exact ⟨measure_mono_null inter_subset_left ((measure_toMeasurable A).trans h),rfl⟩
  have hs : ∀ᵐ ω ∂law, ∀ n, sites ω (magnify N (D n)) = sites ω (magnify N ∅) :=
    ae_all_iff.mpr fun n => scaled_sites hN (hw n)
      ⟨MeasurableSet.empty,Bornology.isBounded_empty⟩ (ht n)
  filter_upwards [hs] with ω hω
  intro i hi
  obtain ⟨n,hn⟩ := exists_nat_gt ‖coord N ω i‖
  have hm : coord N ω i ∈ D n :=
    ⟨subset_toMeasurable _ _ hi,mem_ball_zero_iff.mpr hn⟩
  have hj := (mem_sites ((hw n).magnify hN).bounded (ω := ω) (i := i)).mpr
    ((ContactTransfer.mem_magnify_iff hN).mpr hm)
  rw [hω n,magnify,image_empty,mem_sites Bornology.isBounded_empty] at hj
  exact hj

def boxSample (N : ℝ) (P B U V : Set ℂ) (ω : Circle × ℂ) (n : ℕ) :=
  cmi (Pinned.profile (planeBoxLaw n) (planeBox n) (clip (planeBox n) (coord N ω) P))
    (clip (planeBox n) (coord N ω) U) (clip (planeBox n) (coord N ω) B)
    (clip (planeBox n) (coord N ω) V)

theorem clip_empty {ι : Type*} (X : Finset ι) (p : ι → ℂ) :
    clip X p ∅ = ∅ := by
  ext i
  simp only [mem_clip,notMem_empty,and_false,Finset.notMem_empty]

theorem boxSample_empty (N : ℝ) (B U V : Set ℂ) (ω : Circle × ℂ) (n : ℕ) :
    boxSample N ∅ B U V ω n =
      cmi (Pinned.profile (planeBoxLaw n) (planeBox n) ∅)
        (clip (planeBox n) (coord N ω) U) (clip (planeBox n) (coord N ω) B)
        (clip (planeBox n) (coord N ω) V) := by
  rw [boxSample,clip_empty]

theorem clip_coord (hN : 0 < N) (ha : Window A) (ω : Circle × ℂ) :
    ∀ᶠ n in atTop, clip (planeBox n) (coord N ω) A = sites ω (magnify N A) := by
  filter_upwards [tendsto_planeBox.eventually
    (eventually_ge_atTop (sites ω (magnify N A)))] with n hn
  ext i
  rw [mem_clip,coord,← ContactTransfer.mem_magnify_iff hN,← mem_sites (ha.magnify hN).bounded]
  exact and_iff_right_of_imp fun hi => hn hi

theorem boxSample_limit (ν : CriticalState) (hN : 0 < N) (hp : Window P)
    (hb : Window B) (hu : Window U) (hv : Window V) (ω : Circle × ℂ) :
    Tendsto (boxSample N P B U V ω) atTop
      (𝓝 (pinSample (Pinned.regionProfile (planeLaw ν)) N P B U V ω)) := by
  have ht := tendsto_planeProfile ν (sites ω (magnify N P))
  let F (A : Set ℂ) := sites ω (magnify N A)
  refine (((ht (F U ∪ F B)).add (ht (F B ∪ F V))).sub (ht (F B)) |>.sub
    (ht (F U ∪ F B ∪ F V))).congr' ?_
  filter_upwards [clip_coord hN hp ω,clip_coord hN hb ω,clip_coord hN hu ω,
    clip_coord hN hv ω] with n h₀ h₁ h₂ h₃
  rw [boxSample,h₀,h₁,h₂,h₃]
  rfl

theorem boxSample_limit_empty (ν : CriticalState) (hN : 0 < N)
    (hb : Window B) (hu : Window U) (hv : Window V) (ω : Circle × ℂ) :
    Tendsto (boxSample N ∅ B U V ω) atTop
      (𝓝 (sample (planeEntropy ν) N B U V ω)) := by
  have ht := boxSample_limit ν hN
    (P := ∅) ⟨MeasurableSet.empty,Bornology.isBounded_empty⟩ hb hu hv ω
  have he : Pinned.regionProfile (planeLaw ν) ∅ = planeEntropy ν :=
    funext (Pinned.regionProfile_unpinned _)
  rwa [pinSample_empty,he] at ht

end UniqueCFT.Entropy.Sweep.Curve.Gate
end
