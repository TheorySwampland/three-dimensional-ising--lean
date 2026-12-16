module

public import UniqueCFT.Entropy.TubeArea
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The open arms used by interior probes and the larger arms used on
the lattice. The difference is only a disk boundary. Compactly contained
tests stay inside the moving arms under a perturbation of the radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Set Metric Filter
open scoped Topology
variable {A : Set ℂ} {r a b u v N : ℝ}

/-- Swept part outside the central open disk, including its boundary. -/
def wing (r a b : ℝ) := tube r a b \ ball 0 r

/-- Open part outside the closed disk. -/
def openWing (r a b : ℝ) := tube r a b \ closedBall 0 r

def leftArm (r u : ℝ) := openWing r (-u) 0
def rightArm (r v : ℝ) := openWing r 0 v

/-- Convert a physical window to lattice units by multiplying lengths by N. -/
def magnify (N : ℝ) (A : Set ℂ) := (fun z => N • z) '' A

theorem window_wing (r a b : ℝ) : Window (wing r a b) :=
  (window_tube _ _ _).sdiff (window_ball _ _)

theorem window_openWing (r a b : ℝ) : Window (openWing r a b) :=
  (window_tube _ _ _).sdiff ⟨measurableSet_closedBall,isBounded_closedBall⟩

theorem openWing_subset_wing (r a b : ℝ) : openWing r a b ⊆ wing r a b :=
  sdiff_subset_sdiff_right ball_subset_closedBall

theorem wing_disjoint (r : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Disjoint (wing r (-u) 0) (wing r 0 v) := by
  rw [Set.disjoint_left]
  rintro z ⟨h₁,hn⟩ ⟨h₂,_⟩
  have h₃ : z ∈ tube r (-u) 0 ∩ tube r 0 v := ⟨h₁,h₂⟩
  rw [tube_inter (neg_nonpos.mpr hu) hv,tube_singleton,Complex.ofReal_zero] at h₃
  exact hn h₃

theorem left_right_disjoint (r : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Disjoint (leftArm r u) (rightArm r v) :=
  (wing_disjoint r hu hv).mono (openWing_subset_wing _ _ _) (openWing_subset_wing _ _ _)

theorem leftArm_mono (r : ℝ) (huv : u ≤ v) : leftArm r u ⊆ leftArm r v :=
  sdiff_subset_sdiff (tube_mono (neg_le_neg huv) le_rfl _) Subset.rfl

theorem rightArm_mono (r : ℝ) (huv : u ≤ v) : rightArm r u ⊆ rightArm r v :=
  sdiff_subset_sdiff (tube_mono le_rfl huv _) Subset.rfl

theorem Window.magnify (ha : Window A) (hN : 0 < N) : Window (magnify N A) := by
  refine ⟨(measurableEmbedding_const_smul₀ hN.ne').measurableSet_image.mpr ha.measurable, ?_⟩
  obtain ⟨R,hR⟩ := ha.bounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨N*R,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hN]
  exact mul_le_mul_of_nonneg_left (hR _ hx) hN.le

theorem scale_chord (hN : 0 < N) (r y : ℝ) : chord (N*r) (N*y) = N * chord r y := by
  rw [chord, chord, mul_pow, mul_pow, ← mul_sub, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN.le]

theorem scale_tube (hN : 0 < N) {z : ℂ} :
    N • z ∈ tube (N*r) (N*a) (N*b) ↔ z ∈ tube r a b := by
  simp only [mem_tube,Complex.smul_re,Complex.smul_im,smul_eq_mul,scale_chord hN,
    abs_mul,abs_of_pos hN,← mul_sub,← mul_add,mul_lt_mul_iff_right₀ hN]

theorem magnify_subset_wing (hN : 0 < N) (ha : A ⊆ openWing r a b) :
    magnify N A ⊆ wing (N*r) (N*a) (N*b) := by
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨ht,hd⟩ := openWing_subset_wing _ _ _ (ha hz)
  refine ⟨(scale_tube hN).mpr ht, ?_⟩
  rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hN,
    mul_lt_mul_iff_right₀ hN]
  exact fun h => hd (by rwa [mem_ball,dist_zero_right])

theorem isOpen_openWing_radius (a b : ℝ) :
    IsOpen {p : ℝ × ℂ | p.2 ∈ openWing p.1 a b} := by
  have hc : Continuous (fun p : ℝ × ℂ => chord p.1 p.2.im) :=
    Real.continuous_sqrt.comp
      ((continuous_fst.pow 2).sub ((Complex.continuous_im.comp continuous_snd).pow 2))
  have hx := Complex.continuous_re.comp (continuous_snd (X := ℝ))
  have hy := Complex.continuous_im.comp (continuous_snd (X := ℝ))
  have ht : IsOpen {p : ℝ × ℂ | p.2 ∈ tube p.1 a b} :=
    (isOpen_lt hy.abs continuous_fst).inter
      ((isOpen_lt (continuous_const.sub hc) hx).inter (isOpen_lt hx (continuous_const.add hc)))
  have he : {p : ℝ × ℂ | p.2 ∈ openWing p.1 a b} =
      {p : ℝ × ℂ | p.2 ∈ tube p.1 a b} ∩ {p | p.1 < ‖p.2‖} := by
    ext
    simp only [mem_ofPred_eq, openWing, mem_inter_iff, Set.mem_sdiff, mem_closedBall,
      dist_zero_right, not_le]
  rw [he]
  exact ht.inter (isOpen_lt continuous_fst continuous_snd.norm)

theorem eventually_subset_openWing (ha : Window A) (hi : closure A ⊆ openWing r a b) :
    ∀ᶠ s in 𝓝 r, A ⊆ openWing s a b := by
  obtain ⟨U,V,hu,_,hr,hv,h⟩ := generalized_tube_lemma (isCompact_singleton (x := r))
    ha.bounded.isCompact_closure (isOpen_openWing_radius a b) (by
      rintro ⟨s,z⟩ ⟨hs,hz⟩
      change s = r at hs
      subst s
      exact hi hz)
  filter_upwards [hu.mem_nhds (hr (mem_singleton _))] with s hs
  exact fun z hz => h (show (s,z) ∈ U ×ˢ V from ⟨hs,hv (subset_closure hz)⟩)

theorem eventually_magnify_subset_wing {ι : Type*} {l : Filter ι} {s T : ι → ℝ}
    (ha : Window A) (hi : closure A ⊆ openWing r a b)
    (hs : Tendsto s l (𝓝 r)) (hT : ∀ᶠ i in l, 0 < T i) :
    ∀ᶠ i in l, magnify (T i) A ⊆ wing (T i*s i) (T i*a) (T i*b) := by
  filter_upwards [hs.eventually (eventually_subset_openWing ha hi), hT] with i h₁ h₂
  exact magnify_subset_wing h₂ h₁

end UniqueCFT.Entropy.Sweep
end
