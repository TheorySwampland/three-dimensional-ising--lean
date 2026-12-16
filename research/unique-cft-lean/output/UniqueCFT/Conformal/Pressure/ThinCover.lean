module

public import UniqueCFT.Conformal.Pressure.ThinUnion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A compact roof covers its null deformation

Use a roof twice as high as the target profile. Its half-height
envelope on the untilted plane has slope arbitrarily close to zero.
The resulting inclusion works for every smaller deformation with no
smoothness condition on the latter.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra Set Filter
open UniqueCFT.Modular.Inclusion Notch
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {f g : Profile} {t L : ℝ} {N : Net H}

theorem roof_above_plane (hf : Roof f) (hs : Slope f L) (ht : 0 < t)
    (hl : (t/2 * L)^2 ≤ 1) {z : ℂ} (hz : z ∈ Notch.upper (t • f) 0) :
    plane z ∈ region ((t/2) • f) := by
  have h : t*f z.re < z.im := by simpa [Notch.upper] using hz
  have hp : 0 < z.im := (mul_nonneg ht.le (hf.nonneg _)).trans_lt h
  have h₁ : Slope ((t/2) • f) (t/2 * L) := by
    intro x y
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul,abs_of_pos (half_pos ht),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hs x y) (half_pos ht).le
  refine mem_region_of_height (hf.continuous.const_smul _) h₁ hp ?_
  change t / 2 * f z.re + (t / 2 * L)^2 * z.im / 4 < z.im
  linarith only [h,hp,mul_le_mul_of_nonneg_right hl hp.le]

theorem thin_motion_cut (K : Kinematics G) (ht : 0 < t) (f : Profile) :
    conjugate (ThinFrame.motion K 0 t) (G.net.cut (t • f)) = G.net.cut f := by
  rw [ThinFrame.motion,Weyl.zero,mul_one]
  have he := K.system.dilate (inv_pos.mpr ht) (t • f)
  rw [inv_smul_smul₀ ht.ne'] at he
  exact he

theorem thinAbove_le (K : Kinematics G) (hh : HorizontalRemoval G.net)
    (hf : Roof f) (hg : ∀ x, 2*g x ≤ f x) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ht : 0 < t, thinAbove G.net ht f ≤ G.net.cut g := by
  obtain ⟨L,_,hs⟩ := hf.slope
  have hu : Tendsto (fun t : ℝ => (t/2 * L)^2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => (t/2*L)^2) := by fun_prop
    simpa using hc.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)
      |>.tendsto
  filter_upwards [hu.eventually_lt_const one_pos] with t hl
  intro ht
  have h₀ : planeNet G.net (Notch.upper (t • f) 0) ≤ G.net.cut ((t/2) • f) := by
    have ho := upper_open (roof_scale hf ht) 0
    rw [planeNet_open _ ho]
    apply hh 0 _ _ ho
    intro z hz _
    exact ⟨_,isOpen_region _,roof_above_plane hf hs ht hl.le hz,le_rfl⟩
  have h₁ : t • g ≤ (t/2) • f := by
    intro x
    change t * g x ≤ (t/2) * f x
    linarith only [mul_le_mul_of_nonneg_left (hg x) ht.le]
  have h := conjugate_mono (ThinFrame.motion K 0 t) (h₀.trans (G.net.cut_anti h₁))
  rwa [thin_chart K ht (upper_open (roof_scale hf ht) _),thin_motion_cut K ht] at h

theorem ThinPlane.cover [TopologicalSpace.SeparableSpace H] (p : ThinPlane G)
    (D : CutData K.system) (hh : HorizontalRemoval G.net)
    (hf : Roof f) (hg : ∀ x, 2*g x ≤ f x) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ht : 0 < t, (G.net.cut g).commutant ≤
      join (G.net.cut 0).commutant (thinOpening G.net ht f) := by
  filter_upwards [p.dual D hf,thinAbove_le K hh hf hg] with t h₀ h₁
  intro ht
  have h := anti (h₁ ht)
  rwa [← h₀ ht,PulseWord.Algebra.cap,VonNeumannAlgebra.commutant_commutant] at h

end UniqueCFT.Entropy.Pulse
end
