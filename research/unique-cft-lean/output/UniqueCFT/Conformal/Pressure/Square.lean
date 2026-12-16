module

public import UniqueCFT.Conformal.Pressure.Regular
public import UniqueCFT.Conformal.WordVacuum
public import UniqueCFT.Entropy.Pressure.Density
public import UniqueCFT.Entropy.Pressure.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Opposite pressure from a separated square estimate

The outward chord starts at minus half the gap. A square above that
separation bounds the constant-direction first variation of every
detector in a translated row. The cost of the original probe is absorbed
into the fixed end correction of the row.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge Geometry.Pulse UniqueCFT.Modular.Inclusion PulseWord.Algebra
open Set Filter Topology
open Sweep (PlanarLocal)
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {F X : VonNeumannAlgebra H} {w C R L b : ℝ}
    (D₀ : CutData K.system) (hΩ : ‖G.vacuum‖ = 1)

include D₀ hΩ

theorem outer_chord (hb : 0 < b) (hf : Factor F)
    (hp : Apart (G.net.cut (-(b • (1 : Profile)))) F) :
    first (observe G.vacuum G.net.cut F) 0 1 ≤
      ENNReal.ofReal (mutualInfo G.vacuum F (G.net.cut (-(b • (1 : Profile)))) / b) := by
  let u := b • (1 : Profile)
  have hu := Direction.one.scale hb.le
  have hm := (regular_information D₀ hΩ hu.allowed_neg hf hp).variation
  have hc := (hm.ray_chord Direction.zero Direction.one le_rfl hb).1
  have he : first (information G F (-u)) u 1 = first (observe G.vacuum G.net.cut F) 0 1 := by
    simp only [first, secantRate, information, observe, ← add_assoc, neg_add_cancel, zero_add]
  simp only [zero_smul, zero_add, sub_zero, information, add_zero, neg_add_cancel] at hc
  rw [← he]
  refine hc.trans (ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_right (sub_le_self _ (mutual_nonneg hΩ _ _)) hb.le

variable [TopologicalSpace.SeparableSpace H]
    (hl : PlanarLocal (Pulse.planeNet G.net)) (hu : SquareUpper G.vacuum (Pulse.planeNet G.net) C)

include hl hu

theorem square_total (hw : 0 < w) (hL : 0 < L) (R : ℝ) :
    total G.vacuum G.net.cut (G.net.alg (develop (window w R L))) 0 1 ≤
      ENNReal.ofReal (C*(1+L/(w/2))/(w/2)) := by
  apply total_le
  intro F hF hX
  have ha := (window_apart hl hw R L).mono hX le_rfl
  have hi := G.net.mono (outer_subset hw)
  have he := (hF.mutual_mono hΩ hi ha).trans (hu.halfPlane hΩ hl hw hL hF hX)
  exact (outer_chord D₀ hΩ (half_pos hw) hF (ha.symm.mono hi le_rfl)).trans
    (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right he (half_pos hw).le))

theorem rows (hw : 0 < w) :
    Nonempty (Rows K.system (G.net.alg (gap w w)) (4*C/w^2)) := by
  have he : Nonempty (Pulse.CompactTests G.net (gap w w)) := by
    rw [← develop_gap]
    exact Pulse.compactTests_develop hl (open_below _)
  obtain ⟨d⟩ := he
  refine ⟨⟨d.seq,d.matrices,?_⟩⟩
  intro i L hL
  obtain ⟨T,hT,hsub,hX⟩ := d.support i
  rw [← develop_gap] at hsub
  obtain ⟨U,ho,hc,hi,ht⟩ := Pulse.interior_development (open_below _) hT hsub
  obtain ⟨r,hr⟩ := hc.isBounded.exists_norm_le
  let R := |r|+1
  have hR : 0 < R := by unfold R; positivity
  have hb (z : ℂ) (hz : z ∈ U) : ‖z‖ ≤ R :=
    (hr z (subset_closure hz)).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨C*(1+(2*R+2)/(w/2))/(w/2), Eventually.of_forall fun n => ?_⟩
  let B := (n:ℝ)*L+(2*R+2)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨G.net.alg (develop (window w (R+1) B)), ?_,
    Pulse.approximable_develop hl (open_window _ _ _) (bounded_window _ _ _), ?_, ?_⟩
  · rw [← develop_gap]
    exact G.net.mono (develop_mono (window_below _ _ _))
  · intro j hj
    have h := conjugate_mono (K.system.weyl.op (-(j*L)) 0) (hX.trans (G.net.mono ht))
    have he := K.system.weyl_image (-(j*L)) 0 _ (isOpen_develop ho)
    exact h.trans (he.le.trans (G.net.mono (translated_window (subset_closure.trans hi) hb hw hL
      (Finset.mem_range.mp hj))))
  · apply (square_total D₀ hΩ hl hu hw hB (R+1)).trans_eq
    congr 1
    unfold B
    field_simp
    ring

end UniqueCFT.Entropy.Pressure
end
