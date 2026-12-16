module

public import UniqueCFT.Conformal.Pressure.Budget.Interior
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Finite local prices without a common rate

For any one interior platform, finiteness of an isolated-window
charge suffices. No summable estimates across different widths are
used to construct the guarded schedule.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord.Algebra Pulse Set
open UniqueCFT.Modular.Inclusion
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {w a : ℝ}

theorem finite_probe (K : Kinematics G) (hΩ : ‖G.vacuum‖ = 1) (hw : 0 < w)
    (hc : IsolatedCost G.vacuum (planeNet G.net)) :
    chargeAt G.vacuum (planeNet G.net (above 0)).commutant
      (planeNet G.net (opening (w/2))).commutant (planeNet G.net (probe w)) ≠ ⊤ := by
  let x := -(w/8)
  have hm := chargeAt_conjugate (K.system.weyl.op (-x) 0) hΩ
    (planeNet K.system.net (above 0)).commutant
    (planeNet K.system.net (opening (w/2))).commutant (planeNet K.system.net (probe w))
  have hfix : K.system.weyl.op (-x) 0 G.vacuum = G.vacuum := K.vacuum_weyl _ _
  have ha : (fun z => z + (x:ℂ)) ⁻¹' above 0 = above 0 := by ext z; simp [above]
  rw [hfix,← conjugate_commutant,← conjugate_commutant,Capped.plane_move _ _ (open_above _),
    ha,Capped.plane_move _ _ (opening_open _),Capped.plane_move _ _ (probe_open _)] at hm
  refine ne_top_of_le_ne_top ?_ hm.symm.le
  exact hc.compare hΩ (planeNet_monotone _) (by positivity : 0 < w/16)
    (by linarith : 2*(w/16) < w/4) (by positivity : 0 < w/256)
    (by linarith : w/256 < w/32) (by linarith : w/32 < w/16)
    (by linarith only [sq_pos_of_pos hw]) (fun _ hr => cap_shift hw hr) (probe_shift w)

variable [TopologicalSpace.SeparableSpace H]

theorem price_to_probe {f : Profile} (K : Kinematics G) (v : Vacuum G.vacuum) (hl : Sweep.PlanarLocal (planeNet G.net))
    (hh : HorizontalRemoval G.net) (hw : 0 < w)
    (hd : Direction f)
    (hf : ∀ x, (f+f) x ≠ 0 → |x| ≤ w/32) (hb : ∀ x, (f+f) x ≤ w/512) :
    stepCost G.vacuum (oppositeCut G.net) (G.net.alg (rest (w/2))) f f ≤
      chargeAt G.vacuum (planeNet G.net (above 0)).commutant
        (planeNet G.net (opening (w/2))).commutant (planeNet G.net (probe w)) := by
  let U := oppositeCut G.net 0
  let X := G.net.alg (rest (w/2))
  let E := planeNet G.net (probe w)
  let A := planeNet G.net (opening (w/2))
  have he : Apart U E := probe_apart G w
  have hx : Apart U X := rest_apart G _
  have hxe : Apart X E := by
    rw [show X = _ from rest_eq G.net (w/2)]
    exact hl.locality (rest_probe w)
  have hm : join U X ≤ A.commutant := by
    have hu : Apart U A := by
      dsimp only [U,A]
      rw [base_below]
      exact hl.locality (disjoint_left.mpr (fun z hz hy =>
        (show z.im < 0 from hz).not_ge (show 0 < z.im from hy.2.1).le))
    apply hu.join_left
    rw [show X = _ from rest_eq G.net (w/2)]
    exact hl.locality (rest_opening _)
  have h' : Apart A.commutant E := anti (hl.isotone (probe_inside w))
  have hsym : chargeAt G.vacuum U (join U E) X = chargeAt G.vacuum U (join U X) E :=
    v.symmetric (probe_test hl hw) (rest_test hl (half_pos hw)) he.symm hxe.symm hx
  have hbase : U = (planeNet G.net (above 0)).commutant :=
    (base_below G.net).trans (Notch.half_dual K).symm
  calc
    _ ≤ chargeAt G.vacuum U (join U E) X :=
      chargeAt_le_of_interval v.unit (oppositeCut_mono _ hd.nonneg) (upper_cover hh hw hf hb)
        ((raised_apart G hh hw hf hb).mono
          (oppositeCut_mono _ (le_add_of_nonneg_right hd.nonneg)) le_rfl)
        (hx.join_left hxe.symm)
    _ = chargeAt G.vacuum U (join U X) E := hsym
    _ ≤ chargeAt G.vacuum U A.commutant E :=
      chargeAt_le_of_interval v.unit le_rfl hm he h'
    _ = _ := by rw [hbase]

end UniqueCFT.Entropy.Pressure.Budget
end
