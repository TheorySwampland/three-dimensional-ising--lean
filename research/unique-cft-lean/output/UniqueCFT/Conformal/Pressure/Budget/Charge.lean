module

public import UniqueCFT.Conformal.Pressure.Budget.Test

/-! The price of one outward step follows from a single isolated
tube charge by conditional symmetry. The same argument establishes
commutation before taking any information value. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra Pulse Isolated Set
open UniqueCFT.Modular.Inclusion
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {w r : ℝ} {g : ℝ → ℝ} {f : Profile}

theorem rest_opening (w : ℝ) : Disjoint (remainder w) (opening w) :=
  disjoint_left.mpr (fun _ hz hu => hz.2 (subset_closure hu))

theorem rest_apart (G : Ground H) (w : ℝ) :
    Apart (oppositeCut G.net 0) (G.net.alg (rest w)) :=
  (G.locality.opposite_le 0).trans (anti (G.net.mono inter_subset_left))

theorem probe_apart (G : Ground H) (w : ℝ) :
    Apart (oppositeCut G.net 0) (planeNet G.net (probe w)) := by
  rw [base_below]
  apply planeNet_local _ G.locality
  exact disjoint_left.mpr fun z h hz =>
    (show z.im < 0 from h).not_ge (show 0 < z.im from probe_above w hz).le

theorem raised_apart (G : Ground H) (hh : HorizontalRemoval G.net) (hw : 0 < w)
    (hf : ∀ x, f x ≠ 0 → |x| ≤ w/32) (hb : ∀ x, f x ≤ w/512) :
    Apart (oppositeCut G.net f) (G.net.alg (rest (w/2))) := by
  have hy : Apart (G.net.alg (rest (w/2))) (planeNet G.net (probe w)) := by
    rw [rest_eq]
    exact planeNet_local _ G.locality (rest_probe w)
  exact ((rest_apart G _).join_left hy.symm).mono (upper_cover hh hw hf hb) le_rfl

variable [TopologicalSpace.SeparableSpace H]

theorem price (K : Kinematics G) (v : Vacuum G.vacuum) (hl : Sweep.PlanarLocal (planeNet G.net))
    (hh : HorizontalRemoval G.net) (hw : 0 < w) (hr : r ∈ Ioo (w/32) (w/16))
    (hc : BoundAt G.vacuum (planeNet G.net) g r)
    (hd : Direction f)
    (hf : ∀ x, (f+f) x ≠ 0 → |x| ≤ w/32) (hb : ∀ x, (f+f) x ≤ w/512) :
    stepCost G.vacuum (oppositeCut G.net) (G.net.alg (rest (w/2))) f f ≤
      ENNReal.ofReal (seriesCost r (w/4) g) := by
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
    _ ≤ _ := by
      rw [hbase]
      exact cap_cost K.system v.unit rfl hw hr hc

end UniqueCFT.Entropy.Pressure.Budget
end
