module

public import UniqueCFT.Conformal.Pressure.Budget.Plate
public import UniqueCFT.Conformal.Pressure.Budget.Schedule
public import UniqueCFT.Conformal.Pressure.Budget.Paired
import Mathlib.Tactic.FieldSimp

/-! The physical dimensions of a uniform density. The cap cost pays
for a plate of width and height proportional to ρ. Returning the
vertical coordinate to its original unit gives exactly C / (sρ). -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord.Algebra
open UniqueCFT.Modular.Inclusion MeasureTheory Set
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {a L ρ s x C : ℝ} {i : Rails a L}

namespace Plate

variable (q : Plate G ρ C) (p : Platform i 128 ρ s x)

theorem normalize (D : CutData K.system) (v : Vacuum G.vacuum)
    (ht : Pulse.CompactTests G.net (p.F '' (i.lower ∪ tails a L)))
    (hc : q.compares p) :
    LocalDensity G (G.net.alg (i.lower ∪ tails a L)) p.roof
      (q.interval (x := x)) (C/(s*ρ)) := by
  have hρ := p.room.width
  have hs := p.room.height
  have hr := div_pos hρ hs
  refine ⟨p.bounded, min (s/(2*128)) (q.d.height/(ρ/s)),
    lt_min (by positivity) (div_pos q.d.positive hr),?_⟩
  intro f hf hf' hi hm
  have hi' (y : ℝ) (hy : f y ≠ 0) : |y-x| ≤ Short.width 128 * ρ :=
    (lt_min_iff.mp (hi y hy)).2.le
  have hm' (y : ℝ) : f y ≤ s / (2*128) := (le_min_iff.mp (hm y)).1
  have hb := p.inside hi' hm'
  refine ⟨(G.locality.opposite_le _).trans (anti (G.net.mono hb)),?_⟩
  rw [frame_charge K p (i.open_lower.union (open_tails _ _)) v.unit]
  have hu (y : ℝ) (hy : p.move f y ≠ 0) : |y| ≤ q.radius := by
    have hfy : f (y+x) ≠ 0 := (mul_ne_zero_iff.mp hy).2
    have hb' : |y+x-x| < min q.radius (Short.width 128 * ρ) := hi (y+x) hfy
    rw [add_sub_cancel_right] at hb'
    exact (lt_min_iff.mp hb').1.le
  have hv (y : ℝ) : p.move f y ≤ q.d.height :=
    (le_div_iff₀' hr).mp (le_min_iff.mp (hm (y+x))).2
  refine (q.small p K v (MixedCut.of_cutData D v.unit) ht hc (move_direction p hf)
    (move_compact p hf') hu hv (p.inside_moved hi' hm')).trans ?_
  rw [move_integral,← mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun y => hf.nonneg y)
  refine (mul_le_mul_of_nonneg_right q.price hr.le).trans_eq ?_
  field_simp

theorem patch (D : CutData K.system) (v : Vacuum G.vacuum) (hC : 0 ≤ C)
    (ht : Pulse.CompactTests G.net (p.F '' (i.lower ∪ tails a L)))
    (hc : q.compares p) :
    PatchDensity G (G.net.alg (i.lower ∪ tails a L)) i.g
      (q.interval (x := x)) (C/(s*ρ)) := by
  have hd : Direction (p.roof-i.g) :=
    ⟨sub_nonneg.mpr p.above,p.continuous.sub i.g_cont,_,p.rise⟩
  have he := (q.normalize p D v ht hc).patch K v.unit (MixedCut.of_cutData D v.unit) hd
  rwa [max_eq_left (div_nonneg hC (mul_pos p.room.height p.room.width).le)] at he

theorem rate [TopologicalSpace.SeparableSpace H] (D : CutData K.system) (v : Vacuum G.vacuum) (hC : 0 ≤ C)
    (ht : ∀ L, Pulse.RailTests G.net a L)
    (hc : ∀ {L : ℝ} {i : Rails a L} {x : ℝ} (p : Platform i 128 ρ s x), q.compares p) :
    Rate G a ρ s (C/(s*ρ)) := by
  intro L i x hg hr
  obtain ⟨p⟩ := hr.platform
  exact ⟨_,q.interval_open,q.interval_mem hr.width,
    q.patch p D v hC (plateTests K v (ht L) p hg)
      (hc p)⟩

end Plate
end UniqueCFT.Entropy.Pressure.Budget
end
