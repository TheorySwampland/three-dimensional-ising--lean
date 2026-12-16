module

public import UniqueCFT.Entropy.Pressure.Packing
public import UniqueCFT.Entropy.Planar.Development
public import UniqueCFT.Entropy.Planar.Face
public import UniqueCFT.Geometry.Pulse.CapWindow
import Mathlib.Tactic.Linarith

/-!
# A common square for finitely many horizontal translates

The square extends toward the rear of the testing wedge. Its side length
is the span of the translates plus a fixed overhead depending on the
compact support of the initial matrix probe.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra Set Filter Topology
open Sweep (PlanarLocal)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {S : System H} {X F : VonNeumannAlgebra H} {Ω : H} {w R L C : ℝ}

def window (w R L : ℝ) : Set ℂ :=
  {z | R-L < z.re ∧ z.re < R ∧ -w-L < z.im ∧ z.im < -w}

theorem open_window (w R L : ℝ) : IsOpen (window w R L) := by
  simp only [window, ofPred_and]
  refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_)) <;>
    exact isOpen_lt (by fun_prop) (by fun_prop)

theorem bounded_window (w R L : ℝ) : Bornology.IsBounded (window w R L) := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨|R|+|L|+(|w|+|L|), ?_⟩
  rintro z ⟨h₁,h₂,h₃,h₄⟩
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  exact add_le_add (abs_le.mpr ⟨by linarith [neg_le_abs R, le_abs_self L],
    by linarith [le_abs_self R,abs_nonneg L]⟩)
    (abs_le.mpr ⟨by linarith [le_abs_self w,le_abs_self L],
      by linarith [neg_le_abs w,abs_nonneg L]⟩)

theorem window_below (w R L : ℝ) : window w R L ⊆ below (-w) :=
  fun _ h => h.2.2.2

theorem window_disjoint (hw : 0 < w) (R L : ℝ) :
    Disjoint (window w R L) (above (-(w/2))) := by
  rw [disjoint_left]
  intro z hz he
  have h₁ : z.im < -w := hz.2.2.2
  have h₂ : -(w/2) < z.im := he
  linarith

theorem develop_gap (w : ℝ) : develop (below (-w)) = gap w w :=
  develop_below_plane _

theorem outer_subset (hw : 0 < w) :
    region (-((w/2) • (1 : Profile))) ⊆ develop (above (-(w/2))) := by
  rw [show -((w/2) • (1 : Profile)) = Geometry.Wedge.const (-(w/2)) by
    funext x; simp [Geometry.Wedge.const]]
  rw [region_const, develop_above_plane]
  exact fun _ hp => ⟨(neg_nonpos.mpr (half_pos hw).le).trans_lt hp.1, hp.2⟩

theorem translated_window {U : Set ℂ} (hu : U ⊆ below (-w)) (hb : ∀ z ∈ U, ‖z‖ ≤ R)
    (hw : 0 < w) (hl : 0 < L) {i n : ℕ} (hi : i < n) :
    weylMove (-(i*L)) 0 '' develop U ⊆ develop (window w (R+1) (n*L+(2*R+2))) := by
  have he (t : ℝ) : weylMove t 0 = Geometry.Pulse.move t 0 0 := by
    funext p
    simp [weylMove, nullMove, Geometry.Pulse.move]
  rw [he, ← develop_move]
  apply develop_mono
  intro z hz
  let y := z - ((-(i*L) : ℝ) : ℂ)
  change y ∈ U at hz
  have hx := abs_le.mp ((Complex.abs_re_le_norm y).trans (hb y hz))
  have hy := abs_le.mp ((Complex.abs_im_le_norm y).trans (hb y hz))
  have hv : y.im < -w := hu hz
  simp only [y, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero] at hx hy hv
  have hn := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi.le) hl.le
  have h₁ : 0 ≤ i*L := mul_nonneg (Nat.cast_nonneg _) hl.le
  exact ⟨by linarith, by linarith, by linarith, hv⟩

/-- This input only concerns two bounded time-zero windows. -/
def SquareUpper (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (C : ℝ) : Prop :=
  ∀ {w R L : ℝ}, 0 < w → 0 < L → ∀ W : Set ℂ, IsOpen W → Bornology.IsBounded W →
    W ⊆ above (-(w/2)) → ∀ {F}, Factor F → F ≤ M (window w R L) →
      mutualInfo Ω F (M W) ≤ C*(1+L/(w/2))

theorem window_apart (hl : PlanarLocal (Pulse.planeNet N)) (hw : 0 < w) (R L : ℝ) :
    Apart (N.alg (develop (window w R L))) (N.alg (develop (above (-(w/2))))) := by
  rw [← Pulse.planeNet_open N (open_window _ _ _), ← Pulse.planeNet_open N (open_above _)]
  exact hl.locality (window_disjoint hw R L)

theorem SquareUpper.halfPlane [TopologicalSpace.SeparableSpace H]
    (h : SquareUpper Ω (Pulse.planeNet N) C) (hΩ : ‖Ω‖ = 1)
    (hl : PlanarLocal (Pulse.planeNet N)) (hw : 0 < w) (hL : 0 < L)
    (hf : Factor F) (hx : F ≤ N.alg (develop (window w R L))) :
    mutualInfo Ω F (N.alg (develop (above (-(w/2))))) ≤ C*(1+L/(w/2)) := by
  obtain ⟨d⟩ := Pulse.compactTests_develop hl (open_above (-(w/2)))
  have ha := (window_apart hl hw R L).mono hx le_rfl
  apply le_of_tendsto ((d.matrices.inner Ω).mutual_tendsto hΩ hf ha)
  refine Eventually.of_forall fun n => ?_
  obtain ⟨K,hK,hsub,hS⟩ := d.support n
  obtain ⟨W,ho,hc,hi,hj⟩ := Pulse.interior_development (open_above _) hK hsub
  have hW := subset_closure.trans hi
  have hm := h hw hL W ho (hc.isBounded.subset subset_closure) hW hf
    (R := R) (by rwa [Pulse.planeNet_open N (open_window _ _ _)])
  rw [Pulse.planeNet_open N ho] at hm
  exact (hf.mutual_mono hΩ (hS.trans (N.mono hj))
    (ha.mono le_rfl (N.mono (develop_mono hW)))).trans hm

end UniqueCFT.Entropy.Pressure
end
